/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `lib/common/entropy_common.c` from libzstd (https://github.com/meta/zstd), commit `f8745da6ff1ad1e7bab384bd1f9d742439278e99`, distributed under the BSD License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Bytes

/-!
# Model: libzstd 1.5.7 `HUF_readStats` (weight checks)

`lib/common/entropy_common.c`, `HUF_readStats_body`, after the weights are decoded (directly as
4-bit fields, or with FSE): the per-weight bound, the weight total, the table log, the implied
last weight and the rank-1 check. `hwSize` is `HUF_SYMBOLVALUE_MAX + 1 = 256`, so at most 255
weights are decoded (`oSize >= hwSize` is corrupt in direct mode; FSE decodes at most
`hwSize - 1`). `hufTableLogMax = 12`. `ZSTD_highbit32(v)` is `⌊log₂ v⌋` for `v > 0`;
`(1 << w) >> 1` is `2^(w-1)` for `w ≥ 1` and 0 for `w = 0`. All values fit in `U32`
(`255 · 2^11 < 2^32`).
-/

namespace Rfc8878Zstd.Libzstd

/-- `HUF_TABLELOG_MAX`. -/
def hufTableLogMax : Nat := 12
/-- `hwSize` at the literals caller: `HUF_SYMBOLVALUE_MAX + 1`. -/
def hufHwSize : Nat := 256

/-- `(1 << w) >> 1`. -/
def halfPow (w : Nat) : Nat := 2 ^ w / 2

/-- `HUF_readStats` from the decoded weights: the table log, the symbol count and the weights
with the implied last one, or `corruption_detected`. -/
def readStatsWeights (ws : List Nat) : Except Unit (Nat × Nat × List Nat) :=
  if hufHwSize ≤ ws.length then .error ()
  else if ws.any (fun w => decide (hufTableLogMax < w)) then .error ()
  else
    let weightTotal := (ws.map halfPow).foldr (· + ·) 0
    if weightTotal = 0 then .error ()
    else
      let tableLog := Nat.log2 weightTotal + 1
      if hufTableLogMax < tableLog then .error ()
      else
        let rest := 2 ^ tableLog - weightTotal
        let verif := 2 ^ Nat.log2 rest
        let lastWeight := Nat.log2 rest + 1
        if verif ≠ rest then .error ()
        else
          let all := ws ++ [lastWeight]
          let rank1 := all.count 1
          if rank1 < 2 ∨ rank1 % 2 = 1 then .error ()
          else .ok (tableLog, ws.length + 1, all)

end Rfc8878Zstd.Libzstd
