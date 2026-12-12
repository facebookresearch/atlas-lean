/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.PercentEncoding

/-! # Strict percent-encoding tests -/

namespace Cslib.Encoding.PercentEncoding

private def ascii (s : String) : List UInt8 := s.toUTF8.toList

-- The space octet in RFC 3986 §2.1, with a caller-selected literal byte.
example : encode (fun b => decide (b = 65)) [65, 32, 37, 255] = ascii "A%20%25%FF" := by
  decide +kernel
example : decode (ascii "A%20%25%fF") = some [65, 32, 37, 255] := by decide +kernel

-- Both hex cases decode to the same value. The result is an octet sequence.
example : decode (ascii "%E2%82%AC") = some [0xE2, 0x82, 0xAC] := by decide +kernel
example : decode (ascii "%2f%2F+") = some [47, 47, 43] := by decide +kernel
example : decode (ascii "%2520") = some (ascii "%20") := by decide +kernel
example : decode (ascii "%00%ff") = some [0, 255] := by decide +kernel
example : decode [128, 255] = some [128, 255] := by decide +kernel
example : decode [] = some [] := rfl

example : triplet 0 = ascii "%00" := by decide +kernel
example : triplet 255 = ascii "%FF" := by decide +kernel
example (b : UInt8) : (triplet b).length = 3 := rfl

example : [hexUpper 0, hexUpper 9, hexUpper 10, hexUpper 15] = ascii "09AF" := by
  decide +kernel
example : (ascii "09AFafGg").map hexVal =
    [some 0, some 9, some 10, some 15, some 10, some 15, none, none] := by
  decide +kernel
example : (ascii "09AFaf%").map isUpperHex =
    [true, true, true, true, false, false, false] := by
  decide +kernel

-- Reject truncation and invalid digits in either position, even after a valid triplet.
example : decode (ascii "%") = none := by decide +kernel
example : decode (ascii "%4") = none := by decide +kernel
example : decode (ascii "%G1") = none := by decide +kernel
example : decode (ascii "%20%1G") = none := by decide +kernel

-- Keeping a literal percent invalidates the unconditional round trip.
example : decode (encode (fun _ => true) [37]) ≠ some [37] := by decide +kernel

example (b : UInt8) : hexVal (hexUpper (b >>> 4)) = some (b >>> 4) := hexVal_hexUpper_hi b
example (b : UInt8) : hexVal (hexUpper (b &&& 15)) = some (b &&& 15) := hexVal_hexUpper_lo b
example (b : UInt8) : hexUpper (b >>> 4) ≠ 37 := hexUpper_hi_ne_pct b
example (b : UInt8) : isUpperHex (hexUpper (b >>> 4)) = true := isUpperHex_hi b
example (b : UInt8) : isUpperHex (hexUpper (b &&& 15)) = true := isUpperHex_lo b

example (b : UInt8) (rest : List UInt8) :
    decode (triplet b ++ rest) = (b :: ·) <$> decode rest := decode_triplet_append b rest

example {b : UInt8} (hb : b ≠ 37) (rest : List UInt8) :
    decode (b :: rest) = (b :: ·) <$> decode rest := decode_cons_of_ne hb rest

example (s : List UInt8) : decode (encode (fun b => decide (b = 65)) s) = some s :=
  decode_encode _ (by decide) s

example (keep : UInt8 → Bool) (s : List UInt8) :
    ∀ c ∈ encode keep s, keep c = true ∨ c = 37 ∨ isUpperHex c = true :=
  encode_safe keep s

end Cslib.Encoding.PercentEncoding
