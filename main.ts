import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const PNG_SIGNATURE = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);
const CHANNELS = [1, 0, 3, 1, 2, 0, 4];
const DEFLATE_OPTIONS = { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };
const SMALL_BLOCK_OPTIONS = { ...DEFLATE_OPTIONS, memLevel: 7 };
const WINNER_DEFLATE_OPTIONS = [
  { ...DEFLATE_OPTIONS, strategy: constants.Z_FILTERED },
  { ...DEFLATE_OPTIONS, memLevel: 8 },
];
const PNG_FIXED_BYTES = PNG_SIGNATURE.length + 13 + 3 * 12; // IHDR, IDAT and IEND
const SIGNED_ABS = Uint8Array.from({ length: 256 }, (_, byte) => Math.min(byte, 256 - byte));
const CRC_TABLE = new Uint32Array(256);
for (let byte = 0; byte < CRC_TABLE.length; byte++) {
  let crc = byte;
  for (let bit = 0; bit < 8; bit++) {
    crc = (crc >>> 1) ^ (crc & 1 ? 0xedb88320 : 0);
  }
  CRC_TABLE[byte] = crc;
}

function crc32(bytes, start, end) {
  let crc = 0xffffffff;
  for (let i = start; i < end; i++) {
    crc = CRC_TABLE[(crc ^ bytes[i]) & 255] ^ (crc >>> 8);
  }
  return (crc ^ 0xffffffff) >>> 0;
}

function paeth(left, above, upperLeft) {
  const dl = Math.abs(above - upperLeft);
  const da = Math.abs(left - upperLeft);
  const dul = Math.abs(left + above - 2 * upperLeft);
  if (dl <= da && dl <= dul) return left;
  return da <= dul ? above : upperLeft;
}

function unfilter(raw, stride, height, bpp) {
  const samples = new Uint8Array(stride * height);
  const zeroRow = new Uint8Array(stride);
  let previous = zeroRow;
  for (let y = 0; y < height; y++) {
    const start = y * (stride + 1);
    const filter = raw[start];
    const row = samples.subarray(y * stride, (y + 1) * stride);
    row.set(raw.subarray(start + 1, start + 1 + stride));
    switch (filter) {
      case 0:
        break;
      case 1:
        for (let x = bpp; x < stride; x++) row[x] += row[x - bpp];
        break;
      case 2:
        for (let x = 0; x < stride; x++) row[x] += previous[x];
        break;
      case 3:
        for (let x = 0; x < bpp; x++) row[x] += previous[x] >>> 1;
        for (let x = bpp; x < stride; x++) row[x] += (row[x - bpp] + previous[x]) >>> 1;
        break;
      case 4:
        for (let x = 0; x < bpp; x++) row[x] += previous[x];
        for (let x = bpp; x < stride; x++) {
          row[x] += paeth(row[x - bpp], previous[x], previous[x - bpp]);
        }
        break;
      default:
        throw new Error(`Invalid PNG row filter ${filter}`);
    }
    previous = row;
  }
  return samples;
}

function expandRgba(samples, type, palette, transparency) {
  if (type === 6) return samples;
  const bpp = CHANNELS[type];
  const rgba = new Uint8Array(samples.length / bpp * 4);
  if (type === 3) {
    const entries = palette.length / 3;
    for (let i = 0, j = 0; i < samples.length; i++, j += 4) {
      const index = samples[i];
      if (index >= entries) throw new Error('PNG palette index out of range');
      const p = index * 3;
      rgba[j] = palette[p];
      rgba[j + 1] = palette[p + 1];
      rgba[j + 2] = palette[p + 2];
      rgba[j + 3] = transparency?.[index] ?? 255;
    }
  } else if (type === 2) {
    const key = transparency ? transparency[1] << 16 | transparency[3] << 8 | transparency[5] : -1;
    for (let i = 0, j = 0; i < samples.length; i += 3, j += 4) {
      const r = samples[i];
      const g = samples[i + 1];
      const b = samples[i + 2];
      rgba[j] = r;
      rgba[j + 1] = g;
      rgba[j + 2] = b;
      rgba[j + 3] = (r << 16 | g << 8 | b) === key ? 0 : 255;
    }
  } else {
    const key = transparency?.[1] ?? -1;
    for (let i = 0, j = 0; i < samples.length; i += bpp, j += 4) {
      const grey = samples[i];
      rgba[j] = rgba[j + 1] = rgba[j + 2] = grey;
      rgba[j + 3] = type === 4 ? samples[i + 1] : grey === key ? 0 : 255;
    }
  }
  return rgba;
}

function decodePng(png) {
  if (!png.subarray(0, 8).equals(PNG_SIGNATURE)) throw new Error('Invalid PNG signature');
  let header;
  let palette;
  let transparency;
  const idat = [];
  let ended = false;

  for (let at = 8; at < png.length;) {
    if (at + 12 > png.length) throw new Error('Truncated PNG chunk');
    const length = png.readUInt32BE(at);
    const name = png.toString('ascii', at + 4, at + 8);
    const end = at + 8 + length;
    if (end + 4 > png.length) throw new Error(`Truncated ${name} chunk`);
    if (crc32(png, at + 4, end) !== png.readUInt32BE(end)) {
      throw new Error(`Invalid ${name} CRC`);
    }
    const data = png.subarray(at + 8, end);
    if (!header && name !== 'IHDR') throw new Error('Missing initial IHDR');
    switch (name) {
      case 'IHDR': {
        if (header || length !== 13) throw new Error('Invalid IHDR');
        const width = data.readUInt32BE(0);
        const height = data.readUInt32BE(4);
        const type = data[9];
        if (!width || !height || !CHANNELS[type] || data[8] !== 8 || data[10] || data[11] || data[12]) {
          throw new Error('Unsupported PNG format');
        }
        header = { width, height, type };
        break;
      }
      case 'PLTE':
        if (header.type !== 3 || palette || idat.length || length === 0 || length > 768 || length % 3) {
          throw new Error('Invalid PLTE');
        }
        palette = data;
        break;
      case 'tRNS':
        if (transparency || idat.length) throw new Error('Misplaced tRNS');
        if (header.type === 3) {
          if (!palette || length > palette.length / 3) throw new Error('Invalid palette alpha table');
        } else if (header.type === 0 || header.type === 2) {
          if (length !== 2 * CHANNELS[header.type]) throw new Error('Invalid tRNS length');
          for (let i = 0; i < length; i += 2) {
            if (data[i] !== 0) throw new Error('PNG transparency key exceeds 8 bits');
          }
        } else {
          throw new Error('tRNS used with an alpha channel');
        }
        transparency = data;
        break;
      case 'IDAT':
        if (header.type === 3 && !palette) throw new Error('Missing PLTE');
        idat.push(data);
        break;
      case 'IEND':
        if (length !== 0 || end + 4 !== png.length) throw new Error('Invalid IEND');
        ended = true;
        break;
      default:
        throw new Error(`Unsupported PNG chunk ${name}`);
    }
    at = end + 4;
  }
  if (!ended || idat.length === 0) throw new Error('Incomplete PNG');
  const { width, height, type } = header;
  const bpp = CHANNELS[type];
  const stride = width * bpp;
  const expected = (stride + 1) * height;
  if (expected > 2 ** 30) throw new Error('PNG is too large');
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected });
  if (raw.length !== expected) throw new Error('Incorrect decompressed PNG size');
  return { width, height, rgba: expandRgba(unfilter(raw, stride, height, bpp), type, palette, transparency) };
}

function writePng(width, height, type, compressed, palette, transparency) {
  const header = Buffer.alloc(13);
  header.writeUInt32BE(width, 0);
  header.writeUInt32BE(height, 4);
  header[8] = 8;
  header[9] = type;
  const chunks = [['IHDR', header]];
  if (palette) chunks.push(['PLTE', palette]);
  if (transparency) chunks.push(['tRNS', transparency]);
  chunks.push(['IDAT', compressed], ['IEND', Buffer.alloc(0)]);

  const size = chunks.reduce((total, [, data]) => total + 12 + data.length, PNG_SIGNATURE.length);
  const png = Buffer.allocUnsafe(size);
  png.set(PNG_SIGNATURE);
  let at = PNG_SIGNATURE.length;
  for (const [name, data] of chunks) {
    png.writeUInt32BE(data.length, at);
    png.write(name, at + 4, 4, 'ascii');
    png.set(data, at + 8);
    const end = at + 8 + data.length;
    png.writeUInt32BE(crc32(png, at + 4, end), end);
    at = end + 4;
  }
  return png;
}

function analyse(rgba) {
  const alphaPresent = new Uint8Array(256);
  let colours = new Map();
  let grey = true;
  let transparentRgb = -1;
  let singleTransparentRgb = true;

  for (let i = 0; i < rgba.length; i += 4) {
    const r = rgba[i];
    const g = rgba[i + 1];
    const b = rgba[i + 2];
    const a = rgba[i + 3];
    const rgb = r << 16 | g << 8 | b;
    alphaPresent[a] = 1;
    if (r !== g || r !== b) grey = false;
    if (a === 0 && singleTransparentRgb) {
      if (transparentRgb === -1) transparentRgb = rgb;
      else if (rgb !== transparentRgb) singleTransparentRgb = false;
    }
    if (colours) {
      const word = (rgb << 8 | a) >>> 0;
      const count = colours.get(word);
      if (count === undefined && colours.size === 256) colours = null;
      else colours.set(word, (count ?? 0) + 1);
    }
  }

  const hasPartialAlpha = alphaPresent.subarray(1, 255).includes(1);
  const opaque = !alphaPresent[0] && !hasPartialAlpha;
  let key = -1;
  if (transparentRgb !== -1 && singleTransparentRgb && !hasPartialAlpha) {
    key = transparentRgb;
    // tRNS would also hide opaque pixels whose RGB matches the key.
    for (let i = 0; i < rgba.length; i += 4) {
      if (rgba[i + 3] === 255 && (rgba[i] << 16 | rgba[i + 1] << 8 | rgba[i + 2]) === key) {
        key = -1;
        break;
      }
    }
  }
  return { grey, opaque, colours, key };
}

function paletteForm(rgba, entries) {
  const palette = new Uint8Array(entries.length * 3);
  const alphas = new Uint8Array(entries.length);
  const indices = new Map();
  let alphaLength = 0;

  for (let i = 0; i < entries.length; i++) {
    const { word, r, g, b, a } = entries[i];
    palette[i * 3] = r;
    palette[i * 3 + 1] = g;
    palette[i * 3 + 2] = b;
    alphas[i] = a;
    if (a !== 255) alphaLength = i + 1;
    indices.set(word, i);
  }

  const samples = new Uint8Array(rgba.length / 4);
  for (let i = 0, j = 0; i < rgba.length; i += 4, j++) {
    const word = (rgba[i] << 24 | rgba[i + 1] << 16 | rgba[i + 2] << 8 | rgba[i + 3]) >>> 0;
    samples[j] = indices.get(word);
  }
  const transparency = alphaLength ? alphas.subarray(0, alphaLength) : null;
  return { type: 3, samples, palette, transparency };
}

function similarityOrder(byFrequency) {
  const opaque = byFrequency.filter((entry) => entry.a === 255);
  const ordered = byFrequency.slice(0, byFrequency.length - opaque.length);
  if (opaque.length === 0) return ordered;

  let previous = opaque.shift();
  ordered.push(previous);
  while (opaque.length) {
    let nearest = 0;
    let bestDistance = Infinity;
    for (let i = 0; i < opaque.length; i++) {
      const { r, g, b } = opaque[i];
      const dr = r - previous.r;
      const dg = g - previous.g;
      const db = b - previous.b;
      const distance = dr * dr + dg * dg + db * db;
      if (distance < bestDistance) {
        bestDistance = distance;
        nearest = i;
      }
    }
    // Ties retain frequency order, then RGBA word order.
    previous = opaque.splice(nearest, 1)[0];
    ordered.push(previous);
  }
  return ordered;
}

function* colourForms(rgba) {
  const { grey, opaque, colours, key } = analyse(rgba);
  if (colours) {
    const entries = Array.from(colours, ([word, count]) => {
      const r = word >>> 24;
      const g = word >>> 16 & 255;
      const b = word >>> 8 & 255;
      const a = word & 255;
      return { word, r, g, b, a, count, luminance: 299 * r + 587 * g + 114 * b };
    });
    const byOpacity = (a, b) => Number(a.a === 255) - Number(b.a === 255);
    const byFrequency = [...entries].sort((a, b) => byOpacity(a, b) || b.count - a.count || a.word - b.word);
    const byLuminance = entries.sort((a, b) => byOpacity(a, b) || a.luminance - b.luminance || a.word - b.word);
    const orders = [byFrequency, byLuminance, similarityOrder(byFrequency)];
    for (let i = 0; i < orders.length; i++) {
      const order = orders[i];
      if (orders.slice(0, i).every((earlier) => order.some((entry, j) => entry !== earlier[j]))) {
        yield paletteForm(rgba, order);
      }
    }
  }

  if (grey) {
    if (opaque || key !== -1) {
      const samples = new Uint8Array(rgba.length / 4);
      for (let i = 0, j = 0; i < rgba.length; i += 4, j++) samples[j] = rgba[i];
      const transparency = opaque ? null : Uint8Array.of(0, key & 255);
      yield { type: 0, samples, transparency };
    }
    if (!opaque) {
      const samples = new Uint8Array(rgba.length / 2);
      for (let i = 0, j = 0; i < rgba.length; i += 4, j += 2) {
        samples[j] = rgba[i];
        samples[j + 1] = rgba[i + 3];
      }
      yield { type: 4, samples };
    }
  } else if (!colours && (opaque || key !== -1)) {
    const samples = new Uint8Array(rgba.length / 4 * 3);
    for (let i = 0, j = 0; i < rgba.length; i += 4, j += 3) {
      samples[j] = rgba[i];
      samples[j + 1] = rgba[i + 1];
      samples[j + 2] = rgba[i + 2];
    }
    const transparency = opaque ? null : Uint8Array.of(0, key >>> 16, 0, key >>> 8 & 255, 0, key & 255);
    yield { type: 2, samples, transparency };
  }
  yield { type: 6, samples: rgba };
}

function unfilteredRows(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array((stride + 1) * height);
  for (let y = 0; y < height; y++) {
    raw.set(samples.subarray(y * stride, (y + 1) * stride), y * (stride + 1) + 1);
  }
  return raw;
}

function filterRow(row, previous, bpp, sub, up, average, paethRow) {
  for (let x = 0; x < bpp; x++) {
    const sample = row[x];
    const above = previous[x];
    sub[x] = sample;
    up[x] = paethRow[x] = sample - above;
    average[x] = sample - (above >>> 1);
  }
  for (let x = bpp; x < row.length; x++) {
    const sample = row[x];
    const left = row[x - bpp];
    const above = previous[x];
    sub[x] = sample - left;
    up[x] = sample - above;
    average[x] = sample - ((left + above) >>> 1);
    paethRow[x] = sample - paeth(left, above, previous[x - bpp]);
  }
}

function sameRowFilters(first, second, rowSize) {
  // For the same samples, equal filter bytes imply equal filtered streams.
  for (let offset = 0; offset < first.length; offset += rowSize) {
    if (first[offset] !== second[offset]) return false;
  }
  return true;
}

function filteredCandidates(samples, width, height, bpp) {
  const noneRaw = unfilteredRows(samples, width, height, bpp);
  const stride = width * bpp;
  const rowSize = stride + 1;
  const sumRaw = new Uint8Array(noneRaw.length);
  const entropyRaw = new Uint8Array(sumRaw.length);
  const pairsRaw = new Uint8Array(sumRaw.length);
  const paethRaw = new Uint8Array(sumRaw.length);
  const histogram = new Uint32Array(256);
  const seenPairs = new Uint32Array(65536);
  let pairStamp = 0;
  // With a fixed row length, minimising entropy is equivalent to maximising sum(count * log2(count)).
  const entropyWeights = Float64Array.from({ length: stride + 1 }, (_, count) => count ? count * Math.log2(count) : 0);
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  let previous = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const row = samples.subarray(y * stride, (y + 1) * stride);
    trials[0] = row;
    filterRow(row, previous, bpp, trials[1], trials[2], trials[3], trials[4]);
    let sumFilter = 0;
    let entropyFilter = 0;
    let pairsFilter = 0;
    let bestSum = Infinity;
    let bestEntropyWeight = -Infinity;
    let fewestPairs = Infinity;

    for (let type = 0; type < trials.length; type++) {
      const trial = trials[type];
      histogram.fill(0);
      pairStamp++;
      let previousByte = trial[0];
      histogram[previousByte]++;
      let distinctPairs = 0;
      for (let x = 1; x < stride; x++) {
        const byte = trial[x];
        histogram[byte]++;
        const pair = (previousByte << 8) | byte;
        if (seenPairs[pair] !== pairStamp) {
          seenPairs[pair] = pairStamp;
          distinctPairs++;
        }
        previousByte = byte;
      }
      let sum = 0;
      let entropyWeight = 0;
      for (let byte = 0; byte < histogram.length; byte++) {
        const count = histogram[byte];
        sum += count * SIGNED_ABS[byte];
        entropyWeight += entropyWeights[count];
      }
      if (sum < bestSum) {
        bestSum = sum;
        sumFilter = type;
      }
      // Give equal entropy scores the same tie-break despite floating-point summation order.
      if (entropyWeight > bestEntropyWeight + 1e-9) {
        bestEntropyWeight = entropyWeight;
        entropyFilter = type;
      }
      if (distinctPairs < fewestPairs) {
        fewestPairs = distinctPairs;
        pairsFilter = type;
      }
    }

    const offset = y * rowSize;
    sumRaw[offset] = sumFilter;
    sumRaw.set(trials[sumFilter], offset + 1);
    entropyRaw[offset] = entropyFilter;
    entropyRaw.set(trials[entropyFilter], offset + 1);
    pairsRaw[offset] = pairsFilter;
    pairsRaw.set(trials[pairsFilter], offset + 1);
    paethRaw[offset] = 4;
    paethRaw.set(trials[4], offset + 1);
    previous = row;
  }
  const candidates = [noneRaw, paethRaw, pairsRaw];
  const streams = candidates.filter((raw, i) =>
    candidates.slice(0, i).every((earlier) => !sameRowFilters(raw, earlier, rowSize)));
  return { streams, paethRaw };
}

const DEFLATE_WINDOW = 32768;
const DEFLATE_MAX_MATCH = 258;
// A parse choice stores its length in the low nine bits and its distance above them.
const DEFLATE_DISTANCE_SHIFT = 9;
const DEFLATE_LENGTH_MASK = (1 << DEFLATE_DISTANCE_SHIFT) - 1;
const LENGTH_BASE = Uint16Array.of(3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258);
const LENGTH_EXTRA = Uint8Array.from(LENGTH_BASE, (_, index) =>
  index < 8 || index === 28 ? 0 : (index - 4) >> 2);
const DISTANCE_EXTRA = Uint8Array.from({ length: 30 }, (_, symbol) => Math.max(0, (symbol >> 1) - 1));
const DISTANCE_BASE = Uint16Array.from(DISTANCE_EXTRA, (extra, symbol) =>
  symbol < 4 ? symbol + 1 : 1 + ((2 + (symbol & 1)) << extra));
const LENGTH_SYMBOL = new Uint16Array(DEFLATE_MAX_MATCH + 1);
for (let i = 0; i < LENGTH_BASE.length; i++) {
  LENGTH_SYMBOL.fill(257 + i, LENGTH_BASE[i], LENGTH_BASE[i + 1] ?? LENGTH_SYMBOL.length);
}
const DISTANCE_SYMBOL = new Uint8Array(DEFLATE_WINDOW + 1);
for (let i = 0; i < DISTANCE_BASE.length; i++) {
  DISTANCE_SYMBOL.fill(i, DISTANCE_BASE[i], DISTANCE_BASE[i + 1] ?? DISTANCE_SYMBOL.length);
}

function findDeflateMatches(raw) {
  const lengths = new Uint16Array(raw.length);
  const distances = new Uint16Array(raw.length);
  const nearby = new Uint32Array(raw.length);
  const shortest = raw.length < 1024 * 1024 || raw.length >= 3000000
    ? new Uint32Array(raw.length) : null;
  const head = new Int32Array(1 << 17).fill(-1);
  const prev = new Int32Array(DEFLATE_WINDOW);
  const windowMask = DEFLATE_WINDOW - 1;
  const words = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  let previousLength = 0;
  let previousDistance = 0;

  for (let pos = 0; pos + 2 < raw.length; pos++) {
    const a = raw[pos];
    const b = raw[pos + 1];
    const c = raw[pos + 2];
    const hash = Math.imul((a << 16) | (b << 8) | c, 0x9e3779b1) >>> 15;
    const maxLength = Math.min(DEFLATE_MAX_MATCH, raw.length - pos);
    const oldest = Math.max(0, pos - DEFLATE_WINDOW);
    let bestLength = 2;
    let bestDistance = 0;
    let first = 0;
    let closest = 0;
    let budget = 192;
    for (let candidate = head[hash]; candidate >= oldest && budget > 0; candidate = prev[candidate & windowMask]) {
      budget--;
      if (raw[candidate + bestLength] !== raw[pos + bestLength] ||
          raw[candidate] !== a || raw[candidate + 1] !== b || raw[candidate + 2] !== c) continue;
      const distance = pos - candidate;
      // Moving both starts forward by one preserves all but the first byte of the earlier match.
      let length = distance === previousDistance ? Math.max(3, previousLength - 1) : 3;
      while (length + 4 <= maxLength && words.getUint32(candidate + length) === words.getUint32(pos + length)) {
        length += 4;
      }
      while (length < maxLength && raw[candidate + length] === raw[pos + length]) length++;
      // The hash chain visits distances from shortest to longest.
      if (shortest && !closest && length >= 4) closest = (distance << DEFLATE_DISTANCE_SHIFT) | length;
      if (length <= bestLength) continue;
      // A shorter match can cost fewer bits at a closer distance. Retain the
      // longest match in the first distance code seen while walking the chain.
      if (!first || DISTANCE_SYMBOL[distance] === DISTANCE_SYMBOL[first >>> DEFLATE_DISTANCE_SHIFT]) {
        first = (distance << DEFLATE_DISTANCE_SHIFT) | length;
      }
      bestLength = length;
      bestDistance = distance;
      if (length === maxLength) break;
      if (length >= 128) budget = Math.min(budget, 4);
      else if (length >= 64) budget = Math.min(budget, 12);
      else if (length >= 16) budget = Math.min(budget, 32);
    }
    if (bestDistance) {
      lengths[pos] = bestLength;
      distances[pos] = bestDistance;
      if ((first >>> DEFLATE_DISTANCE_SHIFT) !== bestDistance) nearby[pos] = first;
      // Equal distance codes have equal costs; longer existing matches cover them.
      const closestCode = DISTANCE_SYMBOL[closest >>> DEFLATE_DISTANCE_SHIFT];
      if (closest && closestCode !== DISTANCE_SYMBOL[bestDistance] &&
          closestCode !== DISTANCE_SYMBOL[first >>> DEFLATE_DISTANCE_SHIFT]) shortest[pos] = closest;
    }
    previousLength = bestLength;
    previousDistance = bestDistance;
    // The oldest valid candidate shares this ring slot, so overwrite it after walking the chain.
    prev[pos & windowMask] = head[hash];
    head[hash] = pos;
  }
  return { lengths, distances, nearby, shortest };
}

function lazyDeflateParse(lengths, distances, choices) {
  for (let pos = 0; pos < choices.length;) {
    const length = lengths[pos];
    const step = length >= 3 && lengths[pos + 1] <= length + 1 ? length : 1;
    choices[pos] = step === 1 ? 1 : (distances[pos] << DEFLATE_DISTANCE_SHIFT) | step;
    pos += step;
  }
}

function deflateFrequencies(raw, choices, start = 0, end = raw.length) {
  const literals = new Uint32Array(286);
  const offsets = new Uint32Array(30);
  literals[256] = 1;
  for (let pos = start; pos < end;) {
    const choice = choices[pos];
    const length = choice & DEFLATE_LENGTH_MASK;
    if (length === 1) literals[raw[pos]]++;
    else {
      literals[LENGTH_SYMBOL[length]]++;
      offsets[DISTANCE_SYMBOL[choice >>> DEFLATE_DISTANCE_SHIFT]]++;
    }
    pos += length;
  }
  return { literals, offsets };
}

function limitedCodeLengths(frequencies, maxBits) {
  const lengths = new Uint8Array(frequencies.length);
  const leaves = [];
  for (let symbol = 0; symbol < frequencies.length; symbol++) {
    if (frequencies[symbol]) leaves.push({ weight: frequencies[symbol], symbol });
  }
  if (leaves.length < 2) {
    lengths[leaves[0]?.symbol ?? 0] = 1;
    return lengths;
  }
  leaves.sort((a, b) => a.weight - b.weight || a.symbol - b.symbol);

  // Package-merge pairs the cheapest items at each depth. Counting the leaves in
  // the cheapest 2n - 2 items at the last depth gives optimal bounded lengths.
  const needed = 2 * leaves.length - 2;
  let level = leaves;
  for (let depth = 1; depth < maxBits; depth++) {
    const merged = [];
    let leaf = 0;
    let pair = 0;
    while (merged.length < needed && (leaf < leaves.length || pair + 1 < level.length)) {
      const left = level[pair];
      const right = level[pair + 1];
      const weight = right ? left.weight + right.weight : Infinity;
      if (leaf < leaves.length && leaves[leaf].weight <= weight) {
        merged.push(leaves[leaf++]);
      } else {
        merged.push({ weight, left, right });
        pair += 2;
      }
    }
    level = merged;
  }
  function countLeaves(item) {
    if (item.left) {
      countLeaves(item.left);
      countLeaves(item.right);
    } else {
      lengths[item.symbol]++;
    }
  }
  for (const item of level) countLeaves(item);
  return lengths;
}

// Visit short lengths exhaustively and both ends of the longer length codes.
// Also try the five lengths just below the longest match to adjust token boundaries.
const PARSE_LENGTHS = Uint16Array.of(3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22,
  23, 26, 27, 30, 31, 34, 35, 42, 43, 50, 51, 58, 59, 66, 67, 82, 83, 98, 99, 114, 115, 130, 131,
  162, 163, 194, 195, 226, 227, 257, 259);

const QUICK_PARSE_LENGTHS = Uint16Array.of(3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 259);

function optimalDeflateParse(raw, { lengths, distances, nearby, shortest }, choices, suffixCost, frequencies,
  start = 0, end = raw.length) {
  const literalCosts = limitedCodeLengths(frequencies.literals, 15);
  const distanceCodes = limitedCodeLengths(frequencies.offsets, 15);
  const lengthCosts = Uint8Array.from(LENGTH_SYMBOL, (symbol) =>
    (literalCosts[symbol] || 15) + (LENGTH_EXTRA[symbol - 257] ?? 0));
  const distanceCosts = Uint8Array.from(distanceCodes, (bits, symbol) => (bits || 15) + DISTANCE_EXTRA[symbol]);

  const quick = raw.length >= 600000 && raw.length < 3000000;
  const parseLengths = quick ? QUICK_PARSE_LENGTHS : PARSE_LENGTHS;
  const nearCount = quick ? 2 : 5;
  suffixCost[end] = 0;
  for (let pos = end - 1; pos >= start; pos--) {
    let bestChoice = 1;
    let bestCost = (literalCosts[raw[pos]] || 15) + suffixCost[pos + 1];
    const longest = Math.min(lengths[pos], end - pos);
    if (longest >= 3) {
      const distance = distances[pos];
      const offsetCost = distanceCosts[DISTANCE_SYMBOL[distance]];
      const alternative = nearby[pos];
      const alternativeDistance = alternative >>> DEFLATE_DISTANCE_SHIFT;
      const alternativeCost = distanceCosts[DISTANCE_SYMBOL[alternativeDistance]];
      const alternativeLength = alternativeDistance && alternativeCost < offsetCost
        ? Math.min(alternative & DEFLATE_LENGTH_MASK, longest) : 0;
      const nearLongest = Math.max(3, longest - nearCount);
      for (let length = longest; length >= nearLongest; length--) {
        const useAlternative = length <= alternativeLength;
        const cost = lengthCosts[length] + (useAlternative ? alternativeCost : offsetCost) + suffixCost[pos + length];
        if (cost < bestCost) {
          bestCost = cost;
          bestChoice = ((useAlternative ? alternativeDistance : distance) << DEFLATE_DISTANCE_SHIFT) | length;
        }
      }
      for (let i = 0, length = parseLengths[0]; length < nearLongest; length = parseLengths[++i]) {
        const useAlternative = length <= alternativeLength;
        const cost = lengthCosts[length] + (useAlternative ? alternativeCost : offsetCost) + suffixCost[pos + length];
        if (cost < bestCost) {
          bestCost = cost;
          bestChoice = ((useAlternative ? alternativeDistance : distance) << DEFLATE_DISTANCE_SHIFT) | length;
        }
      }
      if (alternativeLength >= 3 && alternativeLength < nearLongest) {
        const cost = lengthCosts[alternativeLength] + alternativeCost + suffixCost[pos + alternativeLength];
        if (cost < bestCost) {
          bestCost = cost;
          bestChoice = (alternativeDistance << DEFLATE_DISTANCE_SHIFT) | alternativeLength;
        }
      }
      const closest = shortest ? shortest[pos] : 0;
      if (closest) {
        const closestDistance = closest >>> DEFLATE_DISTANCE_SHIFT;
        const closestCost = distanceCosts[DISTANCE_SYMBOL[closestDistance]];
        if (closestCost < offsetCost) {
          const closestLength = Math.min(closest & DEFLATE_LENGTH_MASK, longest);
          const firstLength = closestCost < alternativeCost ? 3 : Math.max(3, alternativeLength + 1);
          for (let length = firstLength; length <= closestLength; length++) {
            const cost = lengthCosts[length] + closestCost + suffixCost[pos + length];
            if (cost < bestCost) {
              bestCost = cost;
              bestChoice = (closestDistance << DEFLATE_DISTANCE_SHIFT) | length;
            }
          }
        }
      }
    }
    suffixCost[pos] = bestCost;
    choices[pos] = bestChoice;
  }
}

const FIXED_LITERAL_LENGTHS = Uint8Array.from({ length: 288 }, (_, symbol) =>
  symbol < 144 ? 8 : symbol < 256 ? 9 : symbol < 280 ? 7 : 8);
const FIXED_DISTANCE_LENGTHS = new Uint8Array(32).fill(5);
const CODE_LENGTH_ORDER = Uint8Array.of(16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15);
const REPEAT_EXTRA = Uint8Array.of(2, 3, 7);

function encodeCodeLengths(literals, offsets) {
  const literalCount = literals.findLastIndex(Boolean) + 1;
  const distanceCount = offsets.findLastIndex(Boolean) + 1;
  const sequence = new Uint8Array(literalCount + distanceCount);
  sequence.set(literals.subarray(0, literalCount));
  sequence.set(offsets.subarray(0, distanceCount), literalCount);
  const runs = [];
  const frequencies = new Uint32Array(19);
  for (let start = 0; start < sequence.length;) {
    const length = sequence[start];
    let end = start + 1;
    while (end < sequence.length && sequence[end] === length) end++;
    let count = end - start;
    start = end;
    if (length) {
      runs.push({ symbol: length, extra: 0 });
      frequencies[length]++;
      count--;
      while (count >= 3) {
        const repeat = Math.min(count, 6);
        runs.push({ symbol: 16, extra: repeat - 3 });
        frequencies[16]++;
        count -= repeat;
      }
    } else {
      while (count >= 11) {
        const repeat = Math.min(count, 138);
        runs.push({ symbol: 18, extra: repeat - 11 });
        frequencies[18]++;
        count -= repeat;
      }
      if (count >= 3) {
        runs.push({ symbol: 17, extra: count - 3 });
        frequencies[17]++;
        count = 0;
      }
    }
    while (count-- > 0) {
      runs.push({ symbol: length, extra: 0 });
      frequencies[length]++;
    }
  }
  // The code-length alphabet must have a complete tree even for a single run symbol.
  if (frequencies.filter(Boolean).length === 1) {
    frequencies[CODE_LENGTH_ORDER.find((symbol) => frequencies[symbol] === 0)] = 1;
  }
  const lengths = limitedCodeLengths(frequencies, 7);
  const count = Math.max(4, CODE_LENGTH_ORDER.findLastIndex((symbol) => lengths[symbol]) + 1);
  let bits = 5 + 5 + 4 + 3 * count;
  for (const { symbol } of runs) bits += lengths[symbol] + (REPEAT_EXTRA[symbol - 16] ?? 0);
  return { literalCount, distanceCount, runs, lengths, count, bits };
}

function canonicalDeflateCodes(lengths) {
  const counts = new Uint16Array(16);
  for (const length of lengths) if (length) counts[length]++;
  const next = new Uint16Array(16);
  for (let length = 1; length < next.length; length++) {
    next[length] = (next[length - 1] + counts[length - 1]) << 1;
  }
  return Uint16Array.from(lengths, (length) => {
    if (length === 0) return 0;
    let code = next[length]++;
    let reversed = 0;
    for (let bit = 0; bit < length; bit++) {
      reversed = (reversed << 1) | (code & 1);
      code >>>= 1;
    }
    return reversed;
  });
}

function deflateTokenBits(frequencies, literals, offsets) {
  let bits = 0;
  for (let symbol = 0; symbol < frequencies.literals.length; symbol++) {
    bits += frequencies.literals[symbol] * (literals[symbol] + (LENGTH_EXTRA[symbol - 257] ?? 0));
  }
  for (let symbol = 0; symbol < frequencies.offsets.length; symbol++) {
    bits += frequencies.offsets[symbol] * (offsets[symbol] + DISTANCE_EXTRA[symbol]);
  }
  return bits;
}

function deflateBlock(frequencies, end) {
  const literals = limitedCodeLengths(frequencies.literals, 15);
  const offsets = limitedCodeLengths(frequencies.offsets, 15);
  const header = encodeCodeLengths(literals, offsets);
  const dynamicBits = 3 + header.bits + deflateTokenBits(frequencies, literals, offsets);
  const fixedBits = 3 + deflateTokenBits(frequencies, FIXED_LITERAL_LENGTHS, FIXED_DISTANCE_LENGTHS);
  if (dynamicBits < fixedBits) return { end, bits: dynamicBits, literals, offsets, header };
  return { end, bits: fixedBits, literals: FIXED_LITERAL_LENGTHS, offsets: FIXED_DISTANCE_LENGTHS, header: null };
}

function deflateSplitTargets(raw) {
  const trials = [];
  if (raw.length < 2) return trials;
  for (let blocks = 2; blocks <= 4; blocks++) {
    trials.push(Array.from({ length: blocks - 1 }, (_, index) => raw.length * (index + 1) / blocks));
  }

  // Slide two adjacent byte histograms and estimate the gain from coding them separately.
  const window = Math.max(4096, Math.ceil(raw.length / 64));
  if (raw.length < 2 * window) return trials;
  let left = new Uint32Array(256);
  let right = new Uint32Array(256);
  for (let pos = 0; pos < window; pos++) left[raw[pos]]++;
  const changes = [];
  for (let cut = window; cut + window <= raw.length; cut += window) {
    right.fill(0);
    for (let pos = cut; pos < cut + window; pos++) right[raw[pos]]++;
    let gain = 2 * window;
    for (let symbol = 0; symbol < 256; symbol++) {
      const a = left[symbol];
      const b = right[symbol];
      if (a && b) gain += a * Math.log2(a) + b * Math.log2(b) - (a + b) * Math.log2(a + b);
    }
    if (gain > 0) changes.push({ cut, gain });
    [left, right] = [right, left];
  }
  changes.sort((a, b) => b.gain - a.gain || a.cut - b.cut);
  const cuts = [];
  for (const { cut } of changes) {
    if (cuts.some((other) => Math.abs(cut - other) < 2 * window)) continue;
    cuts.push(cut);
    trials.push([...cuts].sort((a, b) => a - b));
    if (cuts.length === 3) break;
  }
  return trials;
}

function chooseDeflateBlocks(raw, choices, frequencies, trials) {
  const whole = deflateBlock(frequencies, raw.length);
  let best = { blocks: [whole], bits: whole.bits, choices };
  const snapped = new Map();
  const targets = [...new Set(trials.flat())].sort((a, b) => a - b);
  let before = 0;
  let after = choices[0] & DEFLATE_LENGTH_MASK;
  for (const target of targets) {
    while (after < target) {
      before = after;
      after += choices[after] & DEFLATE_LENGTH_MASK;
    }
    snapped.set(target, target - before <= after - target ? before : after);
  }

  for (const trial of trials) {
    const blocks = [];
    let start = 0;
    let bits = 0;
    for (const end of [...trial.map((target) => snapped.get(target)), raw.length]) {
      if (end === start) continue;
      const block = start === 0 && end === raw.length
        ? whole : deflateBlock(deflateFrequencies(raw, choices, start, end), end);
      blocks.push(block);
      bits += block.bits;
      start = end;
    }
    if (bits < best.bits) best = { blocks, bits, choices };
  }
  return best;
}

class DeflateBitWriter {
  constructor(output) {
    this.output = output;
    this.offset = 2; // Leave space for the zlib header.
    this.pending = 0;
    this.bits = 0;
  }

  write(value, bits) {
    this.pending |= value << this.bits;
    this.bits += bits;
    while (this.bits >= 8) {
      this.output[this.offset++] = this.pending;
      this.pending >>>= 8;
      this.bits -= 8;
    }
  }

  finish() {
    if (this.bits) this.output[this.offset++] = this.pending;
    if (this.offset !== this.output.length - 4) throw new Error('Invalid DEFLATE bit count');
  }
}

function writeDeflateBlock(writer, raw, choices, start, { end, literals, offsets, header }) {
  const literalCodes = canonicalDeflateCodes(literals);
  const distanceCodes = canonicalDeflateCodes(offsets);
  writer.write((header ? 4 : 2) | Number(end === raw.length), 3); // BFINAL and BTYPE.
  if (header) {
    writer.write(header.literalCount - 257, 5);
    writer.write(header.distanceCount - 1, 5);
    writer.write(header.count - 4, 4);
    for (let i = 0; i < header.count; i++) writer.write(header.lengths[CODE_LENGTH_ORDER[i]], 3);
    const codes = canonicalDeflateCodes(header.lengths);
    for (const { symbol, extra } of header.runs) {
      writer.write(codes[symbol], header.lengths[symbol]);
      if (symbol >= 16) writer.write(extra, REPEAT_EXTRA[symbol - 16]);
    }
  }
  for (let pos = start; pos < end;) {
    const choice = choices[pos];
    const length = choice & DEFLATE_LENGTH_MASK;
    if (length === 1) {
      const symbol = raw[pos];
      writer.write(literalCodes[symbol], literals[symbol]);
    } else {
      const symbol = LENGTH_SYMBOL[length];
      const distance = choice >>> DEFLATE_DISTANCE_SHIFT;
      const offset = DISTANCE_SYMBOL[distance];
      writer.write(literalCodes[symbol], literals[symbol]);
      writer.write(length - LENGTH_BASE[symbol - 257], LENGTH_EXTRA[symbol - 257]);
      writer.write(distanceCodes[offset], offsets[offset]);
      writer.write(distance - DISTANCE_BASE[offset], DISTANCE_EXTRA[offset]);
    }
    pos += length;
  }
  writer.write(literalCodes[256], literals[256]);
}

function adler32(raw) {
  let a = 1;
  let b = 0;
  for (let pos = 0; pos < raw.length;) {
    const end = Math.min(pos + 5552, raw.length);
    for (; pos < end; pos++) {
      a += raw[pos];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return (b << 16 | a) >>> 0;
}

function ownDeflate(raw) {
  const matches = findDeflateMatches(raw);
  const choices = new Uint32Array(raw.length);
  const suffixCost = new Uint32Array(raw.length + 1);
  lazyDeflateParse(matches.lengths, matches.distances, choices);
  let frequencies = deflateFrequencies(raw, choices);
  for (let iteration = 0; iteration < 2; iteration++) {
    optimalDeflateParse(raw, matches, choices, suffixCost, frequencies);
    frequencies = deflateFrequencies(raw, choices);
  }

  // Refine the whole-stream model before choosing block boundaries.
  if (raw.length >= 600000) {
    const bestChoices = choices.slice();
    let bestFrequencies = frequencies;
    let bestBits = deflateBlock(frequencies, raw.length).bits;
    for (let iteration = 2; iteration < 4; iteration++) {
      optimalDeflateParse(raw, matches, choices, suffixCost, frequencies);
      frequencies = deflateFrequencies(raw, choices);
      const bits = deflateBlock(frequencies, raw.length).bits;
      if (bits >= bestBits) {
        choices.set(bestChoices);
        frequencies = bestFrequencies;
        break;
      }
      bestBits = bits;
      bestChoices.set(choices);
      bestFrequencies = frequencies;
    }
  }

  const trials = deflateSplitTargets(raw);
  let best = chooseDeflateBlocks(raw, choices, frequencies, trials);
  if (raw.length <= 1024 * 1024 && best.blocks.length === 1) {
    // Keep the two-pass plan available in case the extra cost-model pass regresses.
    const extraChoices = new Uint32Array(raw.length);
    optimalDeflateParse(raw, matches, extraChoices, suffixCost, frequencies);
    const extra = chooseDeflateBlocks(raw, extraChoices, deflateFrequencies(raw, extraChoices), trials);
    if (extra.bits < best.bits) best = extra;
  }

  if (best.blocks.length > 1 || raw.length >= 600000) {
    const blockChoices = best.choices.slice();
    const trialChoices = new Uint32Array(raw.length);
    const blocks = [];
    let start = 0;
    let bits = 0;
    for (const originalBlock of best.blocks) {
      const { end } = originalBlock;
      let block = originalBlock;
      let blockFrequencies = deflateFrequencies(raw, blockChoices, start, end);
      const passes = raw.length >= 600000 ? 8 : 2;
      for (let iteration = 0; iteration < passes; iteration++) {
        optimalDeflateParse(raw, matches, trialChoices, suffixCost, blockFrequencies, start, end);
        const nextFrequencies = deflateFrequencies(raw, trialChoices, start, end);
        const nextBlock = deflateBlock(nextFrequencies, end);
        if (nextBlock.bits >= block.bits) break;
        block = nextBlock;
        blockFrequencies = nextFrequencies;
        blockChoices.set(trialChoices.subarray(start, end), start);
      }
      blocks.push(block);
      bits += block.bits;
      start = end;
    }
    if (bits < best.bits) best = { blocks, bits, choices: blockChoices };
  }

  const huffmanSize = Math.ceil(best.bits / 8);
  const storedSize = raw.length + 5 * Math.max(1, Math.ceil(raw.length / 65535));
  const output = Buffer.allocUnsafe(6 + Math.min(huffmanSize, storedSize));
  output[0] = 0x78; // DEFLATE with a 32 KiB window.
  output[1] = 0xda; // FLEVEL 3, FDICT clear, valid FCHECK.
  if (storedSize < huffmanSize) {
    let offset = 2;
    for (let pos = 0; pos < raw.length;) {
      const length = Math.min(65535, raw.length - pos);
      output[offset] = Number(pos + length === raw.length);
      output.writeUInt16LE(length, offset + 1);
      output.writeUInt16LE(length ^ 0xffff, offset + 3);
      output.set(raw.subarray(pos, pos + length), offset + 5);
      offset += 5 + length;
      pos += length;
    }
  } else {
    const writer = new DeflateBitWriter(output);
    let start = 0;
    for (const block of best.blocks) {
      writeDeflateBlock(writer, raw, best.choices, start, block);
      start = block.end;
    }
    writer.finish();
  }
  output.writeUInt32BE(adler32(raw), output.length - 4);
  return output;
}

function encodePng({ width, height, rgba }) {
  let best;
  let bestSize = Infinity;
  for (const { type, samples, palette, transparency } of colourForms(rgba)) {
    const overhead = PNG_FIXED_BYTES + (palette ? 12 + palette.length : 0)
      + (transparency ? 12 + transparency.length : 0);
    const { streams, paethRaw } = filteredCandidates(samples, width, height, CHANNELS[type]);
    let winnerRaw;
    let winnerCompressed;
    for (const raw of streams) {
      const compressed = deflateSync(raw, DEFLATE_OPTIONS);
      if (!winnerCompressed || compressed.length < winnerCompressed.length) {
        winnerRaw = raw;
        winnerCompressed = compressed;
      }
    }
    for (const options of WINNER_DEFLATE_OPTIONS) {
      if (options.strategy === constants.Z_FILTERED && winnerRaw === streams[0]) continue;
      if (options.memLevel === 8 && winnerCompressed.length < 32768) continue;
      const compressed = deflateSync(winnerRaw, options);
      if (compressed.length < winnerCompressed.length) winnerCompressed = compressed;
    }
    // Smaller DEFLATE blocks can help when row similarity changes across a screenshot.
    if (winnerRaw !== streams[0]) {
      const smallBlocks = deflateSync(paethRaw, SMALL_BLOCK_OPTIONS);
      if (smallBlocks.length < winnerCompressed.length) {
        winnerCompressed = smallBlocks;
        winnerRaw = paethRaw;
      }
    }
    const size = overhead + winnerCompressed.length;
    if (size < bestSize) {
      best = { type, raw: winnerRaw, compressed: winnerCompressed, palette, transparency };
      bestSize = size;
    }
  }
  let compressed = best.compressed;
  try {
    const own = ownDeflate(best.raw);
    const restored = inflateSync(own, { maxOutputLength: best.raw.length });
    if (restored.equals(best.raw) && own.length < compressed.length) compressed = own;
  } catch {
    // Fall back to the ladder's zlib stream if compression or verification fails.
  }
  return writePng(width, height, best.type, compressed, best.palette, best.transparency);
}

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(inputDir, { withFileTypes: true })
  .filter((entry) => entry.isDirectory())
  .map((entry) => entry.name)
  .sort();

for (const id of ids) {
  const inputPath = join(inputDir, id, 'image.png');
  try {
    const png = encodePng(decodePng(readFileSync(inputPath)));
    const destination = join(outputDir, id);
    mkdirSync(destination, { recursive: true });
    writeFileSync(join(destination, 'image.png'), png);
  } catch (error) {
    throw new Error(`${inputPath}: ${error.message}`, { cause: error });
  }
}
