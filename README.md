# png-squeeze-01-run-20261127

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/mohu2x/png-squeeze-01-entry/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/mohu2x/png-squeeze-01-entry/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

## What it does

Losslessly recompresses 1280×720 RGBA PNG screenshots. It reads `/input/<id>/image.png` and writes `/output/<id>/image.png`, with the base directories configurable via `MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR`. Run `node main.ts` on Node.js 22. No dependencies are required.

## How it works

It screens PNG colour forms, including palettes with transparent-first orderings, grey, grey+alpha, RGB, RGBA, and tRNS-key forms. It tries per-row filter heuristics (minimum-sum, minimum-entropy, and fewest distinct byte pairs) and fixed filters, using zlib level-9 trials and comparing complete PNG sizes.

Its own Zopfli-style DEFLATE encoder uses hash-chain LZ77, cost-model optimal parsing, and block splitting with a per-block Huffman choice. It verifies the result by re-inflation and keeps it only when it produces a smaller PNG. The output is deterministic, with two runs producing byte-identical files. Practice-set score was **776,526 / 1,000,000**.

## License

MIT (see [LICENSE](LICENSE)).
