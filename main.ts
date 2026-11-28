import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, deflateRawSync, inflateSync } from 'node:zlib';

const PNG_SIGNATURE = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);
const CHANNELS = [1, 0, 3, 1, 2, 0, 4];
const DEFLATE_OPTIONS = { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };
const SMALL_BLOCK_OPTIONS = { ...DEFLATE_OPTIONS, memLevel: 7 };
const WINNER_DEFLATE_OPTIONS = [
  { ...DEFLATE_OPTIONS, strategy: constants.Z_FILTERED },
  { ...DEFLATE_OPTIONS, memLevel: 8 },
];
const PNG_FIXED_BYTES = PNG_SIGNATURE.length + 13 + 3 * 12; // IHDR, IDAT and IEND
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
  const pairsRaw = new Uint8Array(noneRaw.length);
  const paethRaw = new Uint8Array(noneRaw.length);
  const seenPairs = new Uint32Array(65536);
  let pairStamp = 0;
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  let previous = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const row = samples.subarray(y * stride, (y + 1) * stride);
    trials[0] = row;
    filterRow(row, previous, bpp, trials[1], trials[2], trials[3], trials[4]);
    let pairsFilter = 0;
    let fewestPairs = Infinity;

    for (let type = 0; type < trials.length; type++) {
      const trial = trials[type];
      pairStamp++;
      let previousByte = trial[0];
      let distinctPairs = 0;
      for (let x = 1; x < stride; x++) {
        const byte = trial[x];
        const pair = (previousByte << 8) | byte;
        if (seenPairs[pair] !== pairStamp) {
          seenPairs[pair] = pairStamp;
          // This candidate cannot beat the winner once its count ties.
          if (++distinctPairs >= fewestPairs) break;
        }
        previousByte = byte;
      }
      if (distinctPairs < fewestPairs) {
        fewestPairs = distinctPairs;
        pairsFilter = type;
      }
    }

    const offset = y * rowSize;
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

function findDeflateMatches(raw, searchScale) {
  // Build matches directly in the reusable WASM workspace when supported.
  const workspace = raw.length <= 0x07ffffff ? deflateParseWorkspace(raw).views : null;
  const lengths = workspace ? workspace.lengths.fill(0) : new Uint16Array(raw.length);
  const distances = workspace ? workspace.distances.fill(0) : new Uint16Array(raw.length);
  const nearby = workspace ? workspace.nearby.fill(0) : new Uint32Array(raw.length);
  const shortest = raw.length < 1024 * 1024 || raw.length >= 3000000
    ? (workspace ? workspace.shortest.fill(0) : new Uint32Array(raw.length)) : null;
  if (workspace) {
    const { pointers } = deflateParseWorkspace(raw);
    workspace.matchHead.fill(-1);
    workspace.matchEnds.fill(0);
    // Bound index memory while retaining the original matcher for large inputs.
    // The indexed kernel preserves original candidate order and budget accounting.
    if (raw.length <= 4 * 1024 * 1024) {
      workspace.matchHead8.fill(-1);
      DEFLATE_INDEXED_MATCH_KERNEL(pointers.raw, pointers.lengths, pointers.distances,
        pointers.nearby, pointers.shortest, pointers.matchHead, pointers.matchPrev,
        pointers.matchEnds, pointers.distanceSymbols, raw.length,
        192 * searchScale, 12 * searchScale, 36 * searchScale, 96 * searchScale,
        pointers.matchRanks, pointers.matchHead8, pointers.matchPrev8, pointers.matchRanks8);
    } else {
      DEFLATE_MATCH_KERNEL(pointers.raw, pointers.lengths, pointers.distances,
        pointers.nearby, pointers.shortest, pointers.matchHead, pointers.matchPrev,
        pointers.matchEnds, pointers.distanceSymbols, raw.length,
        192 * searchScale, 12 * searchScale, 36 * searchScale, 96 * searchScale);
    }
    return { lengths, distances, nearby, shortest };
  }
  const head = new Int32Array(1 << 17).fill(-1);
  const prev = new Int32Array(DEFLATE_WINDOW);
  const matchEnds = new Uint32Array(DEFLATE_WINDOW + 1);
  const windowMask = DEFLATE_WINDOW - 1;
  const words = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);

  for (let pos = 0; pos + 2 < raw.length; pos++) {
    const a = raw[pos];
    const b = raw[pos + 1];
    const c = raw[pos + 2];
    const prefix = a | (b << 8) | (c << 16);
    const hash = Math.imul((a << 16) | (b << 8) | c, 0x9e3779b1) >>> 15;
    const maxLength = Math.min(DEFLATE_MAX_MATCH, raw.length - pos);
    const oldest = Math.max(0, pos - DEFLATE_WINDOW);
    let bestLength = 2;
    let bestTail = c;
    let bestDistance = 0;
    let first = 0;
    let closest = 0;
    let budget = 192 * searchScale;
    for (let candidate = head[hash]; candidate >= oldest && budget > 0; candidate = prev[candidate & windowMask]) {
      budget--;
      // candidate < pos <= raw.length - 3, so this four-byte read is in bounds.
      if (raw[candidate + bestLength] !== bestTail ||
          (words.getUint32(candidate, true) & 0xffffff) !== prefix) continue;
      const distance = pos - candidate;
      // For the same distance, every byte before the previously confirmed end
      // still matches after moving both starts forward. This is a lower bound,
      // even if the previous comparison stopped at the maximum match length.
      let length = Math.max(3, matchEnds[distance] - pos);
      while (length + 4 <= maxLength && words.getUint32(candidate + length, true) === words.getUint32(pos + length, true)) {
        length += 4;
      }
      while (length < maxLength && raw[candidate + length] === raw[pos + length]) length++;
      matchEnds[distance] = pos + length;
      // The hash chain visits distances from shortest to longest.
      if (shortest && !closest && length >= 4) closest = (distance << DEFLATE_DISTANCE_SHIFT) | length;
      if (length <= bestLength) continue;
      // A shorter match can cost fewer bits at a closer distance. Retain the
      // longest match in the first distance code seen while walking the chain.
      if (!first || DISTANCE_SYMBOL[distance] === DISTANCE_SYMBOL[first >>> DEFLATE_DISTANCE_SHIFT]) {
        first = (distance << DEFLATE_DISTANCE_SHIFT) | length;
      }
      bestLength = length;
      bestTail = raw[pos + length];
      bestDistance = distance;
      if (length === maxLength) break;
      if (length >= 128) budget = Math.min(budget, 12 * searchScale);
      else if (length >= 64) budget = Math.min(budget, 36 * searchScale);
      else if (length >= 16) budget = Math.min(budget, 96 * searchScale);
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

// Reuse package-merge storage; the encoder runs synchronously.
const HUFFMAN_WEIGHTS = new Float64Array(8192);
const HUFFMAN_LEFT = new Uint16Array(8192);
const HUFFMAN_RIGHT = new Uint16Array(8192);
const HUFFMAN_COUNTS = new Uint16Array(8192);
const HUFFMAN_LEVEL_A = new Uint16Array(576);
const HUFFMAN_LEVEL_B = new Uint16Array(576);

function limitedCodeLengths(frequencies, maxBits) {
  const lengths = new Uint8Array(frequencies.length);
  const leaves = [];
  for (let symbol = 0; symbol < frequencies.length; symbol++) {
    if (frequencies[symbol]) leaves.push(symbol);
  }
  if (leaves.length < 2) {
    lengths[leaves[0] ?? 0] = 1;
    return lengths;
  }
  leaves.sort((a, b) => frequencies[a] - frequencies[b] || a - b);
  const needed = 2 * leaves.length - 2;
  let level = HUFFMAN_LEVEL_A;
  let next = HUFFMAN_LEVEL_B;
  let levelLength = leaves.length;
  let nodes = leaves.length;
  for (let leaf = 0; leaf < leaves.length; leaf++) {
    HUFFMAN_WEIGHTS[leaf] = frequencies[leaves[leaf]];
    level[leaf] = leaf;
  }
  // The unconstrained tree has the same leaf-first tie order as package-merge.
  // Most blocks already fit the limit, avoiding all of its repeated levels.
  let leafHead = 0, parentHead = leaves.length;
  while (nodes < 2 * leaves.length - 1) {
    const left = leafHead < leaves.length &&
      (parentHead >= nodes || HUFFMAN_WEIGHTS[leafHead] <= HUFFMAN_WEIGHTS[parentHead]) ? leafHead++ : parentHead++;
    const right = leafHead < leaves.length &&
      (parentHead >= nodes || HUFFMAN_WEIGHTS[leafHead] <= HUFFMAN_WEIGHTS[parentHead]) ? leafHead++ : parentHead++;
    HUFFMAN_WEIGHTS[nodes] = HUFFMAN_WEIGHTS[left] + HUFFMAN_WEIGHTS[right];
    HUFFMAN_LEFT[nodes] = left;
    HUFFMAN_RIGHT[nodes++] = right;
  }
  HUFFMAN_COUNTS[nodes - 1] = 0;
  for (let node = nodes - 1; node >= leaves.length; node--) {
    const depth = HUFFMAN_COUNTS[node] + 1;
    HUFFMAN_COUNTS[HUFFMAN_LEFT[node]] = depth;
    HUFFMAN_COUNTS[HUFFMAN_RIGHT[node]] = depth;
  }
  let deepest = 0;
  for (let leaf = 0; leaf < leaves.length; leaf++) deepest = Math.max(deepest, HUFFMAN_COUNTS[leaf]);
  if (deepest <= maxBits) {
    for (let leaf = 0; leaf < leaves.length; leaf++) lengths[leaves[leaf]] = HUFFMAN_COUNTS[leaf];
    return lengths;
  }
  nodes = leaves.length;
  for (let depth = 1; depth < maxBits; depth++) {
    let leaf = 0, pair = 0, count = 0;
    while (count < needed && (leaf < leaves.length || pair + 1 < levelLength)) {
      const left = level[pair];
      const right = level[pair + 1];
      const weight = pair + 1 < levelLength ? HUFFMAN_WEIGHTS[left] + HUFFMAN_WEIGHTS[right] : Infinity;
      if (leaf < leaves.length && HUFFMAN_WEIGHTS[leaf] <= weight) {
        next[count++] = leaf++;
      } else {
        HUFFMAN_WEIGHTS[nodes] = weight;
        HUFFMAN_LEFT[nodes] = left;
        HUFFMAN_RIGHT[nodes] = right;
        next[count++] = nodes++;
        pair += 2;
      }
    }
    [level, next] = [next, level];
    levelLength = count;
  }
  HUFFMAN_COUNTS.fill(0, 0, nodes);
  for (let i = 0; i < levelLength; i++) HUFFMAN_COUNTS[level[i]]++;
  // Parents are allocated after their children, so one reverse walk replaces
  // repeated recursive traversals while preserving the package-merge tie order.
  for (let node = nodes - 1; node >= leaves.length; node--) {
    const count = HUFFMAN_COUNTS[node];
    HUFFMAN_COUNTS[HUFFMAN_LEFT[node]] += count;
    HUFFMAN_COUNTS[HUFFMAN_RIGHT[node]] += count;
  }
  for (let leaf = 0; leaf < leaves.length; leaf++) lengths[leaves[leaf]] = HUFFMAN_COUNTS[leaf];
  return lengths;
}

// Visit short lengths exhaustively and both ends of the longer length codes.
// Also try the five lengths just below the longest match to adjust token boundaries.
const PARSE_LENGTHS = Uint16Array.of(3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22,
  23, 26, 27, 30, 31, 34, 35, 42, 43, 50, 51, 58, 59, 66, 67, 82, 83, 98, 99, 114, 115, 130, 131,
  162, 163, 194, 195, 226, 227, 257, 259);

const QUICK_PARSE_LENGTHS = Uint16Array.of(3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 259);

function buildDeflateParseKernel() {
  // Assemble a scalar integer version of the parser below. Keeping the small
  // assembler here makes the single-file program independent of build tools.
  const unsigned = (value) => {
    const bytes = [];
    do { const byte = value & 127; value >>>= 7; bytes.push(byte | (value ? 128 : 0)); } while (value);
    return bytes;
  };
  const constant = (value) => {
    const bytes = [0x41];
    do {
      const byte = value & 127;
      value >>= 7;
      const done = (value === 0 && !(byte & 64)) || (value === -1 && (byte & 64));
      bytes.push(byte | (done ? 0 : 128));
      if (done) break;
    } while (true);
    return bytes;
  };
  const parameters = ['raw', 'lengths', 'distances', 'nearby', 'shortest', 'choices', 'suffix',
    'literalCosts', 'lengthCosts', 'distanceCosts', 'distanceSymbols', 'parseLengths', 'start', 'end', 'nearCount'];
  const locals = ['pos', 'bestChoice', 'bestCost', 'longest', 'distance', 'offsetCost', 'alternative',
    'alternativeDistance', 'alternativeCost', 'alternativeLength', 'nearLongest', 'length', 'useAlternative',
    'cost', 'i', 'closest', 'closestDistance', 'closestCost', 'closestLength', 'firstLength'];
  const indices = Object.fromEntries([...parameters, ...locals].map((name, i) => [name, i]));
  const get = (name) => [0x20, indices[name]];
  const set = (name, value) => [value, 0x21, indices[name]];
  const binary = (opcode, a, b) => [a, b, opcode];
  const add = (a, b) => binary(0x6a, a, b);
  const sub = (a, b) => binary(0x6b, a, b);
  const and = (a, b) => binary(0x71, a, b);
  const lt = (a, b) => binary(0x49, a, b); // unsigned costs and lengths
  const choose = (test, yes, no) => [test, 0x04, 0x7f, yes, 0x05, no, 0x0b];
  const when = (test, body) => [test, 0x04, 0x40, body, 0x0b];
  const loop = (test, body) => [0x02, 0x40, 0x03, 0x40, test, 0x45, 0x0d, 1, body, 0x0c, 0, 0x0b, 0x0b];
  const minimum = (a, b) => choose(lt(a, b), a, b);
  const maximum = (a, b) => choose(binary(0x4a, a, b), a, b); // signed: longest - nearCount can be negative
  const address = (name, index, shift) => add(get(name), shift ? binary(0x74, index, constant(shift)) : index);
  const load = (name, index, shift = 0) => [address(name, index, shift), [0x2d, 0x2f, 0x28][shift], shift, 0];
  const save = (name, index, value) => [address(name, index, 2), value, 0x36, 2, 0];
  const distanceCost = (distance) => load('distanceCosts', load('distanceSymbols', distance));
  const packed = (distance, length) => binary(0x72, binary(0x74, distance, constant(9)), length);
  const suffix = (length) => load('suffix', add(get('pos'), length), 2);
  const update = (cost, distance, length) => [
    set('cost', cost), when(lt(get('cost'), get('bestCost')), [
      set('bestCost', get('cost')), set('bestChoice', packed(distance, length)),
    ]),
  ];
  const select = (test, yes, no) => [yes, no, test, 0x1b];
  const candidateAt = (length) => [
    set('useAlternative', binary(0x4d, length, get('alternativeLength'))),
    update(add(add(load('lengthCosts', length),
      select(get('useAlternative'), get('alternativeCost'), get('offsetCost'))), suffix(length)),
    select(get('useAlternative'), get('alternativeDistance'), get('distance')), length),
  ];
  // Emit the same ascending length trials with constant offsets. Nesting keeps
  // the original stopping condition and strict tie order for shorter matches.
  const sparse = values => Array.from(values).slice(0, -1).reduceRight((tail, length) =>
    when(lt(constant(length), get('nearLongest')), [candidateAt(constant(length)), tail]), []);
  const near = offset => when(binary(0x4f, sub(get('longest'), constant(offset)), get('nearLongest')),
    [candidateAt(sub(get('longest'), constant(offset))), offset < 8 ? near(offset + 1) : []]);
  const closestAt = length => update(add(add(load('lengthCosts', length), get('closestCost')), suffix(length)),
    get('closestDistance'), length);

  const parseBody = (quick) => [
    save('suffix', get('end'), constant(0)),
    set('pos', sub(get('end'), constant(1))),
    loop(binary(0x4e, get('pos'), get('start')), [
      set('bestChoice', constant(1)),
      set('cost', load('literalCosts', load('raw', get('pos')))),
      set('bestCost', add(choose(get('cost'), get('cost'), constant(15)), suffix(constant(1)))),
      set('longest', minimum(load('lengths', get('pos'), 1), sub(get('end'), get('pos')))),
      when(binary(0x4f, get('longest'), constant(3)), [
        set('distance', load('distances', get('pos'), 1)),
        set('offsetCost', distanceCost(get('distance'))),
        set('alternative', load('nearby', get('pos'), 2)),
        set('alternativeDistance', binary(0x76, get('alternative'), constant(9))),
        set('alternativeCost', distanceCost(get('alternativeDistance'))),
        set('alternativeLength', choose(get('alternativeDistance'),
          choose(lt(get('alternativeCost'), get('offsetCost')),
            minimum(and(get('alternative'), constant(511)), get('longest')), constant(0)), constant(0))),
        set('nearLongest', maximum(constant(3), sub(get('longest'), get('nearCount')))),
        near(0),
        sparse(quick ? QUICK_PARSE_LENGTHS : PARSE_LENGTHS),
        when(and(binary(0x4f, get('alternativeLength'), constant(3)), lt(get('alternativeLength'), get('nearLongest'))),
          update(add(add(load('lengthCosts', get('alternativeLength')), get('alternativeCost')), suffix(get('alternativeLength'))),
            get('alternativeDistance'), get('alternativeLength'))),
        set('closest', choose(get('shortest'), load('shortest', get('pos'), 2), constant(0))),
        when(get('closest'), [
          set('closestDistance', binary(0x76, get('closest'), constant(9))),
          set('closestCost', distanceCost(get('closestDistance'))),
          when(lt(get('closestCost'), get('offsetCost')), [
            set('closestLength', minimum(and(get('closest'), constant(511)), get('longest'))),
            set('firstLength', choose(lt(get('closestCost'), get('alternativeCost')), constant(3),
              maximum(constant(3), add(get('alternativeLength'), constant(1))))),
            set('length', get('firstLength')),
            loop(binary(0x4d, add(get('length'), constant(3)), get('closestLength')), [
              ...[0, 1, 2, 3].map(offset => closestAt(add(get('length'), constant(offset)))),
              set('length', add(get('length'), constant(4))),
            ]),
            loop(binary(0x4d, get('length'), get('closestLength')), [
              update(add(add(load('lengthCosts', get('length')), get('closestCost')), suffix(get('length'))),
                get('closestDistance'), get('length')),
              set('length', add(get('length'), constant(1))),
            ]),
          ]),
        ]),
      ]),
      save('suffix', get('pos'), get('bestCost')), save('choices', get('pos'), get('bestChoice')),
      set('pos', sub(get('pos'), constant(1))),
    ]),
  ].flat(Infinity);
  const body = [binary(0x46, load('parseLengths', constant(9), 1), constant(13)),
    0x04, 0x40, parseBody(true), 0x05, parseBody(false), 0x0b].flat(Infinity);
  const string = (value) => [value.length, ...Buffer.from(value)];
  const section = (id, contents) => { const bytes = contents.flat(Infinity); return [id, ...unsigned(bytes.length), ...bytes]; };
  const code = [1, ...unsigned(locals.length), 0x7f, ...body, 0x0b];
  const module = new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [1, 0x60, parameters.length, ...parameters.map(() => 0x7f), 0]),
    ...section(2, [1, string('env'), string('memory'), 2, 0, 1]),
    ...section(3, [1, 0]), ...section(7, [1, string('parse'), 0, 0]),
    ...section(10, [1, unsigned(code.length), code]),
  ]);
  const memory = new WebAssembly.Memory({ initial: 1 });
  return { memory, parse: new WebAssembly.Instance(new WebAssembly.Module(module), { env: { memory } }).exports.parse };
}

const DEFLATE_PARSE_KERNEL = buildDeflateParseKernel();
// Keep the matcher's traversal order and lower-bound cache identical to the JS path.
function buildDeflateMatchKernel(memory) {
  const unsigned = (value) => {
    const bytes = [];
    do { const byte = value & 127; value >>>= 7; bytes.push(byte | (value ? 128 : 0)); } while (value);
    return bytes;
  };
  const constant = (value) => {
    const bytes = [0x41];
    do {
      const byte = value & 127;
      value >>= 7;
      const done = (value === 0 && !(byte & 64)) || (value === -1 && (byte & 64));
      bytes.push(byte | (done ? 0 : 128));
      if (done) return bytes;
    } while (true);
  };
  const parameters = ['raw', 'lengths', 'distances', 'nearby', 'shortest', 'head', 'prev', 'ends',
    'symbols', 'size', 'budgetMax', 'cap128', 'cap64', 'cap16'];
  const locals = ['pos', 'a', 'b', 'c', 'prefix', 'hash', 'maxLength', 'oldest', 'bestLength',
    'bestDistance', 'first', 'closest', 'budget', 'candidate', 'distance', 'length', 'closestCode', 'tailBase'];
  const wideLocals = ['tailMask', 'bestTail'];
  const indices = Object.fromEntries([...parameters, ...locals, ...wideLocals].map((name, i) => [name, i]));
  const get = (name) => [0x20, indices[name]];
  const set = (name, value) => [value, 0x21, indices[name]];
  const op = (code, a, b) => [a, b, code];
  const add = (a, b) => op(0x6a, a, b), sub = (a, b) => op(0x6b, a, b);
  const and = (a, b) => op(0x71, a, b), or = (a, b) => op(0x72, a, b);
  const shift = (a, bits) => op(0x74, a, constant(bits));
  const eq = (a, b) => op(0x46, a, b), lt = (a, b) => op(0x48, a, b);
  const choose = (test, yes, no) => [yes, no, test, 0x1b];
  const when = (test, body) => [test, 0x04, 0x40, body, 0x0b];
  const both = (a, b) => [a, 0x04, 0x7f, b, 0x05, constant(0), 0x0b];
  const branch = (test, yes, no) => [test, 0x04, 0x40, yes, 0x05, no, 0x0b];
  const loop = (test, body) => [0x02, 0x40, 0x03, 0x40, test, 0x45, 0x0d, 1, body, 0x0c, 0, 0x0b, 0x0b];
  const min = (a, b) => choose(lt(a, b), a, b), max = (a, b) => choose(lt(a, b), b, a);
  const address = (name, index, bits) => add(get(name), bits ? shift(index, bits) : index);
  const load = (name, index, bits = 0) => [address(name, index, bits), [0x2d, 0x2f, 0x28][bits], bits, 0];
  const word = (index) => [address('raw', index, 0), 0x28, 0, 0];
  // A longer match must agree on the eight bytes ending at bestLength.
  // Short matches mask every byte preceding the candidate.
  // The workspace reserves 64 leading bytes, keeping that masked load in bounds.
  const wideConstant = (value) => {
    value = BigInt(value);
    const bytes = [0x42];
    while (true) {
      const byte = Number(value & 127n);
      value >>= 7n;
      const done = (value === 0n && !(byte & 64)) || (value === -1n && (byte & 64));
      bytes.push(byte | (done ? 0 : 128));
      if (done) return bytes;
    }
  };
  const tail64 = (index) => op(0x83, [add(get('tailBase'), index), 0x29, 0, 0], get('tailMask'));
  const save = (name, index, value, bits = 2) => [address(name, index, bits), value, [0x3a, 0x3b, 0x36][bits], bits, 0];
  const dist = (value) => op(0x76, value, constant(9));
  const packed = () => or(shift(get('distance'), 9), get('length'));
  const ring = (value) => and(value, constant(32767));
  const body = [
    set('pos', constant(0)),
    loop(lt(add(get('pos'), constant(2)), get('size')), [
      set('a', load('raw', get('pos'))), set('b', load('raw', add(get('pos'), constant(1)))),
      set('c', load('raw', add(get('pos'), constant(2)))),
      set('prefix', or(or(get('a'), shift(get('b'), 8)), shift(get('c'), 16))),
      set('hash', op(0x76, op(0x6c, or(or(shift(get('a'), 16), shift(get('b'), 8)), get('c')),
        constant(0x9e3779b1 | 0)), constant(15))),
      set('maxLength', min(constant(258), sub(get('size'), get('pos')))),
      set('oldest', max(constant(0), sub(get('pos'), constant(32768)))),
      set('tailMask', wideConstant(-1099511627776n)), set('bestLength', constant(2)), set('tailBase', sub(get('raw'), constant(5))), set('bestTail', tail64(get('pos'))), set('bestDistance', constant(0)),
      set('first', constant(0)), set('closest', constant(0)), set('budget', get('budgetMax')),
      set('candidate', load('head', get('hash'), 2)),
      loop(and(op(0x4e, get('candidate'), get('oldest')), lt(constant(0), get('budget'))), [
        set('budget', sub(get('budget'), constant(1))),
        when(both(op(0x51, tail64(get('candidate')), get('bestTail')),
          eq(and(word(get('candidate')), constant(0xffffff)), get('prefix'))), [
          set('distance', sub(get('pos'), get('candidate'))),
          set('length', max(constant(3), sub(load('ends', get('distance'), 2), get('pos')))),
          loop(op(0x4c, add(get('length'), constant(4)), get('maxLength')), [
            // Stop the word loop without loading outside the raw stream.
            when(op(0x47, word(add(get('candidate'), get('length'))), word(add(get('pos'), get('length')))), [0x0c, 2]),
            set('length', add(get('length'), constant(4))),
          ]),
          loop(lt(get('length'), get('maxLength')), [
            when(op(0x47, load('raw', add(get('candidate'), get('length'))), load('raw', add(get('pos'), get('length')))), [0x0c, 2]),
            set('length', add(get('length'), constant(1))),
          ]),
          save('ends', get('distance'), add(get('pos'), get('length'))),
          when(and(and(op(0x47, get('shortest'), constant(0)), eq(get('closest'), constant(0))),
            op(0x4e, get('length'), constant(4))), set('closest', packed())),
          when(lt(get('bestLength'), get('length')), [
            when(or(eq(get('first'), constant(0)), eq(load('symbols', get('distance')), load('symbols', dist(get('first'))))),
              set('first', packed())),
            set('tailMask', op(0x86, wideConstant(-1), [shift(max(constant(0), sub(constant(7), get('length'))), 3), 0xad])), set('bestLength', get('length')), set('tailBase', sub(add(get('raw'), get('length')), constant(7))), set('bestTail', tail64(get('pos'))),
            set('bestDistance', get('distance')),
            branch(eq(get('length'), get('maxLength')), set('budget', constant(0)), [
              when(op(0x4e, get('length'), constant(16)), set('budget', min(get('budget'),
                choose(op(0x4e, get('length'), constant(128)), get('cap128'),
                  choose(op(0x4e, get('length'), constant(64)), get('cap64'), get('cap16')))))),
            ]),
          ]),
        ]),
        set('candidate', load('prev', ring(get('candidate')), 2)),
      ]),
      when(get('bestDistance'), [
        save('lengths', get('pos'), get('bestLength'), 1), save('distances', get('pos'), get('bestDistance'), 1),
        when(op(0x47, dist(get('first')), get('bestDistance')), save('nearby', get('pos'), get('first'))),
        set('closestCode', load('symbols', dist(get('closest')))),
        when(and(op(0x47, get('closest'), constant(0)), and(
          op(0x47, get('closestCode'), load('symbols', get('bestDistance'))),
          op(0x47, get('closestCode'), load('symbols', dist(get('first')))))), save('shortest', get('pos'), get('closest'))),
      ]),
      save('prev', ring(get('pos')), load('head', get('hash'), 2)), save('head', get('hash'), get('pos')),
      set('pos', add(get('pos'), constant(1))),
    ]),
  ].flat(Infinity);
  const string = (value) => [value.length, ...Buffer.from(value)];
  const section = (id, contents) => { const bytes = contents.flat(Infinity); return [id, ...unsigned(bytes.length), ...bytes]; };
  const code = [2, ...unsigned(locals.length), 0x7f, ...unsigned(wideLocals.length), 0x7e, ...body, 0x0b];
  const module = new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [1, 0x60, parameters.length, ...parameters.map(() => 0x7f), 0]),
    ...section(2, [1, string('env'), string('memory'), 2, 0, 1]),
    ...section(3, [1, 0]), ...section(7, [1, string('match'), 0, 0]),
    ...section(10, [1, unsigned(code.length), code]),
  ]);
  return new WebAssembly.Instance(new WebAssembly.Module(module), { env: { memory } }).exports.match;
}
const DEFLATE_MATCH_KERNEL = buildDeflateMatchKernel(DEFLATE_PARSE_KERNEL.memory);
function buildDeflateIndexedMatchKernel(memory) {
  const unsigned = (value) => {
    const bytes = [];
    do { const byte = value & 127; value >>>= 7; bytes.push(byte | (value ? 128 : 0)); } while (value);
    return bytes;
  };
  const constant = (value) => {
    const bytes = [0x41];
    do {
      const byte = value & 127;
      value >>= 7;
      const done = (value === 0 && !(byte & 64)) || (value === -1 && (byte & 64));
      bytes.push(byte | (done ? 0 : 128));
      if (done) return bytes;
    } while (true);
  };
  const parameters = ['raw', 'lengths', 'distances', 'nearby', 'shortest', 'head', 'prev', 'ends',
    'symbols', 'size', 'budgetMax', 'cap128', 'cap64', 'cap16', 'ranks', 'head8', 'prev8', 'ranks8'];
  const locals = ['pos', 'a', 'b', 'c', 'prefix', 'hash', 'maxLength', 'oldest', 'bestLength',
    'bestDistance', 'first', 'closest', 'rankLimit', 'candidate', 'distance', 'length', 'closestCode', 'tailBase', 'tailOffset', 'candidateRank', 'priorCandidate', 'hash8', 'chain'];
  const wideLocals = ['tailMask', 'bestTail'];
  const indices = Object.fromEntries([...parameters, ...locals, ...wideLocals].map((name, i) => [name, i]));
  const get = (name) => [0x20, indices[name]];
  const set = (name, value) => [value, 0x21, indices[name]];
  const op = (code, a, b) => [a, b, code];
  const add = (a, b) => op(0x6a, a, b), sub = (a, b) => op(0x6b, a, b);
  const and = (a, b) => op(0x71, a, b), or = (a, b) => op(0x72, a, b);
  const shift = (a, bits) => op(0x74, a, constant(bits));
  const eq = (a, b) => op(0x46, a, b), lt = (a, b) => op(0x48, a, b);
  const choose = (test, yes, no) => [yes, no, test, 0x1b];
  const when = (test, body) => [test, 0x04, 0x40, body, 0x0b];
  const both = (a, b) => [a, 0x04, 0x7f, b, 0x05, constant(0), 0x0b];
  const branch = (test, yes, no) => [test, 0x04, 0x40, yes, 0x05, no, 0x0b];
  const loop = (test, body) => [0x02, 0x40, 0x03, 0x40, test, 0x45, 0x0d, 1, body, 0x0c, 0, 0x0b, 0x0b];
  const min = (a, b) => choose(lt(a, b), a, b), max = (a, b) => choose(lt(a, b), b, a);
  const address = (name, index, bits) => add(get(name), bits ? shift(index, bits) : index);
  const load = (name, index, bits = 0) => [address(name, index, bits), [0x2d, 0x2f, 0x28][bits], bits, 0];
  const word = (index) => [address('raw', index, 0), 0x28, 0, 0];
  // A longer match must agree on the eight bytes ending at bestLength.
  // Short matches mask every byte preceding the candidate.
  // The workspace reserves 64 leading bytes, keeping that masked load in bounds.
  const wideConstant = (value) => {
    value = BigInt(value);
    const bytes = [0x42];
    while (true) {
      const byte = Number(value & 127n);
      value >>= 7n;
      const done = (value === 0n && !(byte & 64)) || (value === -1n && (byte & 64));
      bytes.push(byte | (done ? 0 : 128));
      if (done) return bytes;
    }
  };
  const tail64 = (index) => op(0x83, [add(get('tailBase'), index), 0x29, 0, 0], get('tailMask'));
  const save = (name, index, value, bits = 2) => [address(name, index, bits), value, [0x3a, 0x3b, 0x36][bits], bits, 0];
  const dist = (value) => op(0x76, value, constant(9));
  const packed = () => or(shift(get('distance'), 9), get('length'));
  const ring = (value) => and(value, constant(32767));
  const nextCandidate = () => sub(load('chain', add(get('candidate'), get('tailOffset')), 2), get('tailOffset'));
  const body = [
    // Index the same three-byte hash chain at every position, including future
    // tail positions. Ordinals let a tail-chain jump charge every skipped
    // original candidate against the unchanged search budget.
    set('pos', constant(0)),
    loop(lt(add(get('pos'), constant(2)), get('size')), [
      set('hash', op(0x76, op(0x6c, or(or(shift(load('raw', get('pos')), 16),
        shift(load('raw', add(get('pos'), constant(1))), 8)), load('raw', add(get('pos'), constant(2)))),
        constant(0x9e3779b1 | 0)), constant(15))),
      set('candidate', load('head', get('hash'), 2)),
      save('prev', get('pos'), get('candidate')),
      branch(op(0x4e, get('candidate'), constant(0)),
        save('ranks', get('pos'), add(load('ranks', get('candidate'), 2), constant(1))),
        save('ranks', get('pos'), constant(1))),
      save('head', get('hash'), get('pos')),
      when(lt(add(get('pos'), constant(7)), get('size')), [
        set('hash8', op(0x76, op(0x6c, op(0x73, word(get('pos')),
          op(0x6c, word(add(get('pos'), constant(4))), constant(0x85ebca6b | 0))),
          constant(0x9e3779b1 | 0)), constant(15))),
        set('candidate', load('head8', get('hash8'), 2)),
        save('prev8', get('pos'), get('candidate')),
        branch(op(0x4e, get('candidate'), constant(0)),
          save('ranks8', get('pos'), add(load('ranks8', get('candidate'), 2), constant(1))),
          save('ranks8', get('pos'), constant(1))),
        save('head8', get('hash8'), get('pos')),
      ]),
      set('pos', add(get('pos'), constant(1))),
    ]),
    set('pos', constant(0)),
    loop(lt(add(get('pos'), constant(2)), get('size')), [
      set('a', load('raw', get('pos'))), set('b', load('raw', add(get('pos'), constant(1)))),
      set('c', load('raw', add(get('pos'), constant(2)))),
      set('prefix', or(or(get('a'), shift(get('b'), 8)), shift(get('c'), 16))),
      set('maxLength', min(constant(258), sub(get('size'), get('pos')))),
      set('oldest', max(constant(0), sub(get('pos'), constant(32768)))),
      set('tailMask', wideConstant(-1099511627776n)), set('bestLength', constant(2)), set('tailBase', sub(get('raw'), constant(5))), set('bestTail', tail64(get('pos'))), set('bestDistance', constant(0)),
      set('first', constant(0)), set('closest', constant(0)), set('rankLimit', sub(load('ranks', get('pos'), 2), get('budgetMax'))),
      set('chain', get('prev')), set('tailOffset', constant(0)),
      set('candidate', load('prev', get('pos'), 2)),
      loop(op(0x4e, get('candidate'), get('oldest')), [
        // A candidate in the original hash bucket has an ordinal. The
        // inclusive rankLimit is exactly the last ordinal its budget can visit.
        // Different prefixes cannot match; skipping them never refunds budget.
        when(op(0x47, and(word(get('candidate')), constant(0xffffff)), get('prefix')),
          [set('candidate', nextCandidate()), 0x0c, 1]),
        set('candidateRank', load('ranks', get('candidate'), 2)),
        when(lt(get('candidateRank'), get('rankLimit')), [0x0c, 2]),
        when(op(0x51, tail64(get('candidate')), get('bestTail')), [
          set('distance', sub(get('pos'), get('candidate'))),
          set('length', max(constant(3), sub(load('ends', get('distance'), 2), get('pos')))),
          loop(op(0x4c, add(get('length'), constant(4)), get('maxLength')), [
            // Stop the word loop without loading outside the raw stream.
            when(op(0x47, word(add(get('candidate'), get('length'))), word(add(get('pos'), get('length')))), [0x0c, 2]),
            set('length', add(get('length'), constant(4))),
          ]),
          loop(lt(get('length'), get('maxLength')), [
            when(op(0x47, load('raw', add(get('candidate'), get('length'))), load('raw', add(get('pos'), get('length')))), [0x0c, 2]),
            set('length', add(get('length'), constant(1))),
          ]),
          save('ends', get('distance'), add(get('pos'), get('length'))),
          when(and(and(op(0x47, get('shortest'), constant(0)), eq(get('closest'), constant(0))),
            op(0x4e, get('length'), constant(4))), set('closest', packed())),
          when(lt(get('bestLength'), get('length')), [
            when(or(eq(get('first'), constant(0)), eq(load('symbols', get('distance')), load('symbols', dist(get('first'))))),
              set('first', packed())),
            set('tailMask', op(0x86, wideConstant(-1), [shift(max(constant(0), sub(constant(7), get('length'))), 3), 0xad])), set('bestLength', get('length')), set('tailBase', sub(add(get('raw'), get('length')), constant(7))), set('bestTail', tail64(get('pos'))),
            set('bestDistance', get('distance')),
            branch(eq(get('length'), get('maxLength')), [0x0c, 4], [
              when(op(0x4e, get('length'), constant(16)), set('rankLimit', max(get('rankLimit'), sub(get('candidateRank'),
                choose(op(0x4e, get('length'), constant(128)), get('cap128'),
                  choose(op(0x4e, get('length'), constant(64)), get('cap64'), get('cap16'))))))),
            ]),
            // Choose a traversal index, never a different search budget.
            // A sparser eight-byte tail chain can skip failed comparisons;
            // otherwise continue directly down the original three-byte chain.
            branch(both(op(0x4e, get('length'), constant(7)),
              lt(load('ranks8', sub(add(get('pos'), get('length')), constant(7)), 2),
                op(0x76, load('ranks', get('pos'), 2), constant(2)))), [
              set('chain', get('prev8')), set('tailOffset', sub(get('length'), constant(7))),
              set('priorCandidate', get('candidate')),
              set('candidate', sub(load('chain', add(get('pos'), get('tailOffset')), 2), get('tailOffset'))),
              loop(op(0x4e, get('candidate'), get('priorCandidate')), set('candidate', nextCandidate())),
            ], [
              set('chain', get('prev')), set('tailOffset', constant(0)),
              set('candidate', load('prev', get('candidate'), 2)),
            ]),
            0x0c, 2,
          ]),
        ]),
        set('candidate', nextCandidate()),
      ]),
      when(get('bestDistance'), [
        save('lengths', get('pos'), get('bestLength'), 1), save('distances', get('pos'), get('bestDistance'), 1),
        when(op(0x47, dist(get('first')), get('bestDistance')), save('nearby', get('pos'), get('first'))),
        set('closestCode', load('symbols', dist(get('closest')))),
        when(and(op(0x47, get('closest'), constant(0)), and(
          op(0x47, get('closestCode'), load('symbols', get('bestDistance'))),
          op(0x47, get('closestCode'), load('symbols', dist(get('first')))))), save('shortest', get('pos'), get('closest'))),
      ]),
      set('pos', add(get('pos'), constant(1))),
    ]),
  ].flat(Infinity);
  const string = (value) => [value.length, ...Buffer.from(value)];
  const section = (id, contents) => { const bytes = contents.flat(Infinity); return [id, ...unsigned(bytes.length), ...bytes]; };
  const code = [2, ...unsigned(locals.length), 0x7f, ...unsigned(wideLocals.length), 0x7e, ...body, 0x0b];
  const module = new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [1, 0x60, parameters.length, ...parameters.map(() => 0x7f), 0]),
    ...section(2, [1, string('env'), string('memory'), 2, 0, 1]),
    ...section(3, [1, 0]), ...section(7, [1, string('match'), 0, 0]),
    ...section(10, [1, unsigned(code.length), code]),
  ]);
  return new WebAssembly.Instance(new WebAssembly.Module(module), { env: { memory } }).exports.match;
}
const DEFLATE_INDEXED_MATCH_KERNEL = buildDeflateIndexedMatchKernel(DEFLATE_PARSE_KERNEL.memory);

let parseWorkspace;
function deflateParseWorkspace(raw) {
  if (parseWorkspace?.raw === raw) return parseWorkspace;
  const quick = raw.length >= 600000 && raw.length < 3000000;
  const parseLengths = quick && raw.length > 1024 * 1024 ? QUICK_PARSE_LENGTHS : PARSE_LENGTHS;
  let next = 64; // Zero remains the null pointer for the optional shortest array.
  const fields = [];
  const field = (name, Type, count, source) => {
    next = Math.ceil(next / 4) * 4;
    fields.push({ name, Type, count, source, offset: next });
    next += count * Type.BYTES_PER_ELEMENT;
  };
  field('raw', Uint8Array, raw.length, raw);
  field('lengths', Uint16Array, raw.length);
  field('distances', Uint16Array, raw.length);
  field('nearby', Uint32Array, raw.length);
  if (raw.length < 1024 * 1024 || raw.length >= 3000000) field('shortest', Uint32Array, raw.length);
  field('choices', Uint32Array, raw.length);
  field('suffix', Uint32Array, raw.length + 1);
  field('literalCosts', Uint8Array, 286);
  field('lengthCosts', Uint8Array, LENGTH_SYMBOL.length);
  field('distanceCosts', Uint8Array, 30);
  field('distanceSymbols', Uint8Array, DISTANCE_SYMBOL.length, DISTANCE_SYMBOL);
  field('parseLengths', Uint16Array, parseLengths.length, parseLengths);
  field('matchHead', Int32Array, 1 << 17);
  field('matchPrev', Int32Array, raw.length <= 4 * 1024 * 1024 ? Math.max(raw.length, DEFLATE_WINDOW) : DEFLATE_WINDOW);
  if (raw.length <= 4 * 1024 * 1024) {
    field('matchRanks', Uint32Array, raw.length);
    field('matchPrev8', Int32Array, raw.length);
    field('matchRanks8', Uint32Array, raw.length);
    field('matchHead8', Int32Array, 1 << 17);
  }
  field('matchEnds', Uint32Array, DEFLATE_WINDOW + 1);
  const { memory } = DEFLATE_PARSE_KERNEL;
  const pages = Math.ceil(next / 65536);
  if (memory.buffer.byteLength < pages * 65536) memory.grow(pages - memory.buffer.byteLength / 65536);
  const views = {}, pointers = { shortest: 0 };
  for (const { name, Type, count, source, offset } of fields) {
    views[name] = new Type(memory.buffer, offset, count);
    pointers[name] = offset;
    if (source) views[name].set(source);
  }
  parseWorkspace = { raw, views, pointers, args: [pointers.raw, pointers.lengths, pointers.distances,
    pointers.nearby, pointers.shortest, pointers.choices, pointers.suffix, pointers.literalCosts,
    pointers.lengthCosts, pointers.distanceCosts, pointers.distanceSymbols, pointers.parseLengths] };
  return parseWorkspace;
}

function optimalDeflateParse(raw, { lengths, distances, nearby, shortest }, choices, suffixCost, frequencies,
  start = 0, end = raw.length) {
  const literalCosts = limitedCodeLengths(frequencies.literals, 15);
  const distanceCodes = limitedCodeLengths(frequencies.offsets, 15);
  const lengthCosts = Uint8Array.from(LENGTH_SYMBOL, (symbol) =>
    (literalCosts[symbol] || 15) + (LENGTH_EXTRA[symbol - 257] ?? 0));
  const distanceCosts = Uint8Array.from(distanceCodes, (bits, symbol) => (bits || 15) + DISTANCE_EXTRA[symbol]);

  const quick = raw.length >= 600000 && raw.length < 3000000;
  const parseLengths = quick && raw.length > 1024 * 1024 ? QUICK_PARSE_LENGTHS : PARSE_LENGTHS;
  const nearCount = 8;
  // The literal-only path bounds every chosen cost by 15 * (end - start).
  // This conservative limit also keeps every trial sum and position in i32.
  // Larger inputs retain the JavaScript implementation below.
  if (raw.length <= 0x07ffffff) {
    const { views, args } = deflateParseWorkspace(raw);
    const unchanged = parseWorkspace.lastStart === start && parseWorkspace.lastEnd === end &&
      literalCosts.every((cost, i) => cost === views.literalCosts[i]) &&
      lengthCosts.every((cost, i) => cost === views.lengthCosts[i]) &&
      distanceCosts.every((cost, i) => cost === views.distanceCosts[i]);
    if (!unchanged) {
      views.literalCosts.set(literalCosts);
      views.lengthCosts.set(lengthCosts);
      views.distanceCosts.set(distanceCosts);
      DEFLATE_PARSE_KERNEL.parse(...args, start, end, nearCount);
      parseWorkspace.lastStart = start;
      parseWorkspace.lastEnd = end;
    }
    if (choices !== views.choices) choices.set(views.choices.subarray(start, end), start);
    return { literals: literalCosts, offsets: distanceCodes };
  }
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
  return { literals: literalCosts, offsets: distanceCodes };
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

function improveCodeLengthHeader(literals, offsets, original) {
  const sequence = new Uint8Array(original.literalCount + original.distanceCount);
  sequence.set(literals.subarray(0, original.literalCount));
  sequence.set(offsets.subarray(0, original.distanceCount), original.literalCount);
  const runEnds = new Uint16Array(sequence.length);
  for (let pos = sequence.length - 1; pos >= 0; pos--) {
    runEnds[pos] = sequence[pos] === sequence[pos + 1] ? runEnds[pos + 1] : pos + 1;
  }
  const costs = new Uint32Array(sequence.length + 1);
  const choices = new Uint16Array(sequence.length);
  let best = original;
  for (const missingCost of [7, 3]) {
    let model = original;
    for (let iteration = 0; iteration < 4; iteration++) {
      for (let pos = sequence.length - 1; pos >= 0; pos--) {
        const value = sequence[pos];
        let cost = (model.lengths[value] || missingCost) + costs[pos + 1];
        let choice = (1 << 5) | value;
        const available = runEnds[pos] - pos;
        for (let symbol = 16; symbol <= 18; symbol++) {
          if (symbol === 16 ? pos === 0 || sequence[pos - 1] !== value : value !== 0) continue;
          const minimum = symbol === 18 ? 11 : 3;
          const maximum = Math.min(available, symbol === 16 ? 6 : symbol === 17 ? 10 : 138);
          const tokenCost = (model.lengths[symbol] || missingCost) + REPEAT_EXTRA[symbol - 16];
          for (let count = maximum; count >= minimum; count--) {
            const trial = tokenCost + costs[pos + count];
            if (trial < cost) { cost = trial; choice = (count << 5) | symbol; }
          }
        }
        costs[pos] = cost;
        choices[pos] = choice;
      }
      const runs = [];
      const frequencies = new Uint32Array(19);
      for (let pos = 0; pos < sequence.length;) {
        const choice = choices[pos];
        const symbol = choice & 31;
        const count = choice >>> 5;
        runs.push({ symbol, extra: symbol < 16 ? 0 : count - (symbol === 18 ? 11 : 3) });
        frequencies[symbol]++;
        pos += count;
      }
      if (frequencies.filter(Boolean).length === 1) {
        frequencies[CODE_LENGTH_ORDER.find((symbol) => frequencies[symbol] === 0)] = 1;
      }
      const lengths = limitedCodeLengths(frequencies, 7);
      const count = Math.max(4, CODE_LENGTH_ORDER.findLastIndex((symbol) => lengths[symbol]) + 1);
      let bits = 5 + 5 + 4 + 3 * count;
      for (const { symbol } of runs) bits += lengths[symbol] + (REPEAT_EXTRA[symbol - 16] ?? 0);
      const next = { literalCount: original.literalCount, distanceCount: original.distanceCount, runs, lengths, count, bits };
      if (bits < best.bits) best = next;
      if (lengths.every((length, symbol) => length === model.lengths[symbol])) break;
      model = next;
    }
  }
  return best;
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
  for (let blocks = 2; blocks <= 6; blocks++) {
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
    if (cuts.length === 5) break;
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

function indexedDeflateFrequencies(raw, choices, positions) {
  // Snapshot the unchanged token stream every 256 tokens. A query adds the
  // two partial buckets to an exact integer difference of complete buckets.
  const bucketSize = 256;
  const symbols = 316;
  const tokenCount = positions.length - 1;
  const prefix = new Uint32Array((Math.floor(tokenCount / bucketSize) + 1) * symbols);
  const counts = new Uint32Array(symbols);
  for (let index = 0; index < tokenCount; index++) {
    const pos = positions[index];
    const choice = choices[pos];
    const length = choice & DEFLATE_LENGTH_MASK;
    if (length === 1) counts[raw[pos]]++;
    else {
      counts[LENGTH_SYMBOL[length]]++;
      counts[286 + DISTANCE_SYMBOL[choice >>> DEFLATE_DISTANCE_SHIFT]]++;
    }
    if ((index + 1) % bucketSize === 0) prefix.set(counts, (index + 1) / bucketSize * symbols);
  }
  return (low, high) => {
    const literals = new Uint32Array(286);
    const offsets = new Uint32Array(30);
    const first = Math.ceil(low / bucketSize);
    const last = Math.floor(high / bucketSize);
    let firstEnd = high;
    let lastStart = high;
    if (first < last) {
      const a = first * symbols;
      const b = last * symbols;
      for (let symbol = 0; symbol < 286; symbol++) literals[symbol] = prefix[b + symbol] - prefix[a + symbol];
      for (let symbol = 0; symbol < 30; symbol++) offsets[symbol] = prefix[b + 286 + symbol] - prefix[a + 286 + symbol];
      firstEnd = first * bucketSize;
      lastStart = last * bucketSize;
    }
    for (let index = low; index < high; index++) {
      if (index === firstEnd) index = lastStart;
      if (index === high) break;
      const pos = positions[index];
      const choice = choices[pos];
      const length = choice & DEFLATE_LENGTH_MASK;
      if (length === 1) literals[raw[pos]]++;
      else {
        literals[LENGTH_SYMBOL[length]]++;
        offsets[DISTANCE_SYMBOL[choice >>> DEFLATE_DISTANCE_SHIFT]]++;
      }
    }
    literals[256] = 1;
    return { literals, offsets };
  };
}

function refineDeflateSplits(raw, choices, initial, recursive = false) {
  const positions = [0];
  for (let pos = 0; pos < raw.length;) {
    pos += choices[pos] & DEFLATE_LENGTH_MASK;
    positions.push(pos);
  }
  const frequenciesAt = indexedDeflateFrequencies(raw, choices, positions);
  const indexOf = (position) => {
    let low = 0, high = positions.length - 1;
    while (low < high) {
      const middle = (low + high) >>> 1;
      if (positions[middle] < position) low = middle + 1;
      else high = middle;
    }
    return low;
  };
  const cache = new Map();
  const blockAt = (low, high) => {
    const key = low + ':' + high;
    let block = cache.get(key);
    if (!block) {
      block = deflateBlock(frequenciesAt(low, high), positions[high]);
      cache.set(key, block);
    }
    return block;
  };
  const search = (low, high, original = -1) => {
    let cut = original;
    let bits = original < 0 ? Infinity : blockAt(low, original).bits + blockAt(original, high).bits;
    const probe = (middle) => {
      if (middle <= low || middle >= high) return;
      const cost = blockAt(low, middle).bits + blockAt(middle, high).bits;
      if (cost < bits) { bits = cost; cut = middle; }
    };
    let step = Math.max(1, Math.floor((high - low) / 16));
    for (let middle = low + step; middle < high; middle += step) probe(middle);
    while (step > 1) {
      step = Math.max(1, Math.floor(step / 2));
      const middle = cut;
      probe(middle - step);
      probe(middle + step);
    }
    return { cut, bits, gain: blockAt(low, high).bits - bits };
  };
  const cuts = [0, ...initial.blocks.map((block) => indexOf(block.end))];
  for (let i = 1; i + 1 < cuts.length; i++) {
    cuts[i] = search(cuts[i - 1], cuts[i + 1], cuts[i]).cut;
  }
  if (recursive) {
    const candidates = new Map();
    while (cuts.length < 17) {
      let winner = -1, bestSplit;
      for (let i = 0; i + 1 < cuts.length; i++) {
        if (cuts[i + 1] - cuts[i] < 256) continue;
        const key = cuts[i] + ':' + cuts[i + 1];
        let split = candidates.get(key);
        if (!split) { split = search(cuts[i], cuts[i + 1]); candidates.set(key, split); }
        if (split.gain > 0 && (!bestSplit || split.gain > bestSplit.gain)) { winner = i; bestSplit = split; }
      }
      if (winner < 0) break;
      cuts.splice(winner + 1, 0, bestSplit.cut);
    }
  }
  const blocks = cuts.slice(1).map((high, i) => blockAt(cuts[i], high));
  const bits = blocks.reduce((sum, block) => sum + block.bits, 0);
  return bits < initial.bits ? { blocks, bits, choices } : initial;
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

function ownDeflate(raw, screenedBytes) {
  // Keep compact streams deep and reinvest the faster parser in larger streams.
  const searchScale = raw.length <= 1024 * 1024 ? (screenedBytes < 32768 ? 64 : 16) : 10;
  const matches = findDeflateMatches(raw, searchScale);
  const choices = new Uint32Array(raw.length);
  const suffixCost = raw.length > 0x07ffffff ? new Uint32Array(raw.length + 1) : null;
  lazyDeflateParse(matches.lengths, matches.distances, choices);
  let frequencies = deflateFrequencies(raw, choices);
  for (let iteration = 0; iteration < 2; iteration++) {
    optimalDeflateParse(raw, matches, choices, suffixCost, frequencies);
    frequencies = deflateFrequencies(raw, choices);
  }

  // Refine the whole-stream model before choosing block boundaries.
  if (raw.length >= 600000) {
    const trialChoices = raw.length <= 0x07ffffff
      ? deflateParseWorkspace(raw).views.choices : new Uint32Array(raw.length);
    let bestBits = deflateBlock(frequencies, raw.length).bits;
    for (let iteration = 2; iteration < 4; iteration++) {
      optimalDeflateParse(raw, matches, trialChoices, suffixCost, frequencies);
      const nextFrequencies = deflateFrequencies(raw, trialChoices);
      const bits = deflateBlock(nextFrequencies, raw.length).bits;
      if (bits >= bestBits) break;
      bestBits = bits;
      choices.set(trialChoices);
      frequencies = nextFrequencies;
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

  best = refineDeflateSplits(raw, best.choices, best, true);

  if (best.blocks.length > 1 || raw.length >= 600000) {
    // Each block keeps its boundaries and accepts only strict improvements.
    // Consequently their total never regresses, so no rollback copy is needed.
    const blockChoices = best.choices;
    const trialChoices = raw.length <= 0x07ffffff
      ? deflateParseWorkspace(raw).views.choices : new Uint32Array(raw.length);
    const blocks = [];
    let start = 0;
    let bits = 0;
    for (const originalBlock of best.blocks) {
      const { end } = originalBlock;
      let block = originalBlock;
      let blockFrequencies = deflateFrequencies(raw, blockChoices, start, end);
      const passes = raw.length >= 600000 ? 8 : 2;
      const patience = end - start <= 1024 * 1024 && originalBlock.bits < 262144 ? 2 : 1;
      let misses = 0;
      for (let iteration = 0; iteration < passes; iteration++) {
        const model = optimalDeflateParse(raw, matches, trialChoices, suffixCost, blockFrequencies, start, end);
        const nextFrequencies = deflateFrequencies(raw, trialChoices, start, end);
        const nextBlock = deflateBlock(nextFrequencies, end);
        blockFrequencies = nextFrequencies;
        if (nextBlock.bits < block.bits) {
          block = nextBlock;
          blockChoices.set(trialChoices.subarray(start, end), start);
          misses = 0;
        } else if (++misses >= patience) break;
        if (nextBlock.header && nextBlock.literals.every((length, symbol) => length === model.literals[symbol]) &&
            nextBlock.offsets.every((length, symbol) => length === model.offsets[symbol])) break;
      }
      blocks.push(block);
      bits += block.bits;
      start = end;
    }
    if (bits < best.bits) best = { blocks, bits, choices: blockChoices };
  }

  // Reparse only blocks whose final boundary refinement changed their range.
  const finalSplit = refineDeflateSplits(raw, best.choices, best, true);
  if ((raw.length > 1024 * 1024 || screenedBytes >= 32768) && finalSplit !== best) {
    const originalRanges = new Set();
    let start = 0;
    for (const block of best.blocks) {
      originalRanges.add(start + ':' + block.end);
      start = block.end;
    }
    const trialChoices = raw.length <= 0x07ffffff
      ? deflateParseWorkspace(raw).views.choices : new Uint32Array(raw.length);
    const blocks = [];
    let bits = 0;
    start = 0;
    for (const original of finalSplit.blocks) {
      let block = original;
      const end = block.end;
      if (!originalRanges.has(start + ':' + end)) {
        const frequencies = deflateFrequencies(raw, finalSplit.choices, start, end);
        optimalDeflateParse(raw, matches, trialChoices, suffixCost, frequencies, start, end);
        const next = deflateBlock(deflateFrequencies(raw, trialChoices, start, end), end);
        if (next.bits < block.bits) {
          block = next;
          finalSplit.choices.set(trialChoices.subarray(start, end), start);
        }
      }
      blocks.push(block);
      bits += block.bits;
      start = end;
    }
    best = { blocks, bits, choices: finalSplit.choices };
  } else best = finalSplit;

  for (const block of best.blocks) {
    if (!block.header) continue;
    const header = improveCodeLengthHeader(block.literals, block.offsets, block.header);
    const delta = header.bits - block.header.bits;
    block.bits += delta;
    best.bits += delta;
    block.header = header;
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

// Score real DEFLATE output for short bands, carrying the selected 32 KiB
// history forward. Every alternative is a legal PNG filtering of the same rows.
function groupedFilters(samples, width, height, bpp, baseline, groupRows = 16) {
  const stride = width * bpp;
  const rowSize = stride + 1;
  // Score one band at a time so the five filter alternatives can share scratch.
  const fixed = Array.from({ length: 5 }, () => new Uint8Array(rowSize * Math.min(groupRows, height)));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  let previous = new Uint8Array(stride);
  const raw = new Uint8Array(baseline.length);
  for (let y = 0; y < height; y += groupRows) {
    const endRow = Math.min(height, y + groupRows);
    for (let rowIndex = y; rowIndex < endRow; rowIndex++) {
      const row = samples.subarray(rowIndex * stride, (rowIndex + 1) * stride);
      trials[0] = row;
      filterRow(row, previous, bpp, trials[1], trials[2], trials[3], trials[4]);
      const offset = (rowIndex - y) * rowSize;
      for (let type = 0; type < 5; type++) {
        fixed[type][offset] = type;
        fixed[type].set(trials[type], offset + 1);
      }
      previous = row;
    }
    const start = y * rowSize;
    const end = endRow * rowSize;
    const options = { level: 6, memLevel: 5,
      dictionary: raw.subarray(Math.max(0, start - 32768), start) };
    let bestCost = Infinity;
    let best;
    const baselineGroup = baseline.subarray(start, end);
    const candidates = [baselineGroup, ...fixed.map((candidate) => candidate.subarray(0, end - start))];
    for (const group of candidates) {
      if (group !== baselineGroup && sameRowFilters(group, baselineGroup, rowSize)) continue;
      const cost = deflateRawSync(group, options).length;
      if (cost < bestCost) {
        bestCost = cost;
        best = group;
      }
    }
    raw.set(best, start);
  }
  return raw;
}

function encodePng({ width, height, rgba }) {
  let best;
  let bestSize = Infinity;
  let bestProbeSize = Infinity;
  for (const { type, samples, palette, transparency } of colourForms(rgba)) {
    const overhead = PNG_FIXED_BYTES + (palette ? 12 + palette.length : 0)
      + (transparency ? 12 + transparency.length : 0);
    const { streams, paethRaw } = filteredCandidates(samples, width, height, CHANNELS[type]);
    let winnerRaw;
    let winnerCompressed;
    // Use a cheap probe to avoid expensive trials of clearly worse filters.
    const probeSizes = streams.map((raw) => deflateSync(raw, { level: 1, memLevel: 8 }).length);
    const probeSize = Math.min(...probeSizes) + overhead;
    if (probeSize > bestProbeSize * 1.20) continue;
    const probeLimit = Math.min(...probeSizes) * 1.20;
    for (let streamIndex = 0; streamIndex < streams.length; streamIndex++) {
      if (probeSizes[streamIndex] > probeLimit) continue;
      const raw = streams[streamIndex];
      const compressed = deflateSync(raw, DEFLATE_OPTIONS);
      if (!winnerCompressed || compressed.length < winnerCompressed.length) {
        winnerRaw = raw;
        winnerCompressed = compressed;
      }
    }
    // A distant colour-form runner-up rarely recovers with the option ladder.
    if (overhead + winnerCompressed.length > bestSize * 1.05) continue;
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
      best = { type, samples, raw: winnerRaw, compressed: winnerCompressed, palette, transparency };
      bestSize = size;
      bestProbeSize = probeSize;
    }
  }
  // Restrict the additional filter search to the winning color form.
  const baseline = best.raw;
  const grouped = groupedFilters(best.samples, width, height, CHANNELS[best.type], baseline);
  const groupCompressed = deflateSync(grouped, DEFLATE_OPTIONS);
  if (groupCompressed.length < best.compressed.length) {
    best.raw = grouped;
    best.compressed = groupCompressed;
  }
  // Fine grayscale detail can benefit from changing filters within a band.
  if (best.type === 0) {
    const perRow = groupedFilters(best.samples, width, height, CHANNELS[best.type], baseline, 1);
    const perRowCompressed = deflateSync(perRow, DEFLATE_OPTIONS);
    if (perRowCompressed.length < best.compressed.length) {
      best.raw = perRow;
      best.compressed = perRowCompressed;
    }
  }
  let compressed = best.compressed;
  try {
    const own = ownDeflate(best.raw, best.compressed.length);
    const restored = inflateSync(own, { maxOutputLength: best.raw.length });
    if (restored.equals(best.raw) && own.length < compressed.length) compressed = own;
  } catch {
    // Fall back to the ladder's zlib stream if compression or verification fails.
  } finally {
    // Keep the WASM allocation, but release references to the completed image.
    parseWorkspace = undefined;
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
