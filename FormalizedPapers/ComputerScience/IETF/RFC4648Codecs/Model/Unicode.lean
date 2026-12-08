/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `folly/Unicode.cpp` from folly (https://github.com/meta/folly), commit `96786bdfde5c1b46b042f9c76879cc908c639599`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-!
# folly `Unicode.cpp`

Transcribed from `folly/Unicode.cpp`. `uint32_t` values here stay
below `2^26`, so `Nat` arithmetic is exact; `fst` is an `unsigned char`, so each shift is reduced
mod 256. A decoder result is `some (code point, bytes consumed)`, or `none` where the C++
throws. The skipping decoder is modeled on non-empty ranges.
-/

namespace FollyCodec.Model.Unicode

/-- `unicode_code_point_to_utf8` (the bytes; `size` is their number). -/
def toUtf8 (cp : Nat) : List UInt8 :=
  if cp ≤ 0x7f then [UInt8.ofNat cp]
  else if cp ≤ 0x7FF then [UInt8.ofNat (0xC0 ||| cp >>> 6), UInt8.ofNat (0x80 ||| 0x3f &&& cp)]
  else if cp ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 ||| cp >>> 12), UInt8.ofNat (0x80 ||| 0x3f &&& cp >>> 6),
     UInt8.ofNat (0x80 ||| 0x3f &&& cp)]
  else if cp ≤ 0x10FFFF then
    [UInt8.ofNat (0xF0 ||| cp >>> 18), UInt8.ofNat (0x80 ||| 0x3f &&& cp >>> 12),
     UInt8.ofNat (0x80 ||| 0x3f &&& cp >>> 6), UInt8.ofNat (0x80 ||| 0x3f &&& cp)]
  else []

/-- `bitMask` in `utf8ToCodePoint`. -/
def bitMask : Nat → Nat
  | 0 => (1 <<< 7) - 1
  | 1 => (1 <<< 11) - 1
  | 2 => (1 <<< 16) - 1
  | _ => (1 <<< 21) - 1

/-- The `for` loop of `utf8ToCodePoint` from index `i`, over the bytes `p[i..e)`. `fst` is the
lead byte shifted left `i` times, `d` the value so far. `(d & ~bitMask[i - 1]) == 0` is written
`d ≤ bitMask (i - 1)`, its meaning for a mask of low bits. -/
def loop (i fst d : Nat) : List UInt8 → Option (Nat × Nat)
  | [] => none
  | tmp :: rest =>
    if i = 4 then none
    else if (tmp.toNat &&& 0xC0) ≠ 0x80 then none
    else
      let d := d <<< 6 ||| (tmp.toNat &&& 0x3F)
      let fst := (fst <<< 1) % 256
      if (fst &&& 0x80) = 0 then
        let d := d &&& bitMask i
        if d ≤ bitMask (i - 1) then none
        else if i = 2 ∧ 0xD800 ≤ d ∧ d ≤ 0xDFFF then none
        else if d > 0x10FFFF then none
        else some (d, i + 1)
      else loop (i + 1) fst d rest

/-- `utf8ToCodePoint(p, e, /*skipOnError=*/false)`. -/
def utf8ToCodePoint : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b0 :: rest =>
    if (b0.toNat &&& 0x80) = 0 then some (b0.toNat, 1)
    else if (b0.toNat &&& 0xC0) ≠ 0xC0 then none
    else loop 1 ((b0.toNat <<< 1) % 256) b0.toNat rest

/-- `utf8ToCodePoint(p, e, /*skipOnError=*/true)` on a non-empty range: every error returns
U+FFFD and advances one byte. The empty range is outside the model. -/
def utf8ToCodePointSkip : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b :: rest =>
    match utf8ToCodePoint (b :: rest) with
    | some r => some r
    | none => some (0xFFFD, 1)

end FollyCodec.Model.Unicode
