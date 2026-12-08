/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Utf8
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Model.Unicode
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Relation.Utf8

/-! RFC 3629 §7 examples and rejections, through the specification and folly's decoder. -/

namespace FollyCodecTest.Utf8

open FollyCodec.Spec.Utf8 FollyCodec.Model.Unicode

/-- Decode a whole byte sequence with `decode1`. -/
def decodeAll : Nat → List UInt8 → Option (List Nat)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, s => do
    let (c, n) ← decode1 s
    let rest ← decodeAll fuel (s.drop n)
    pure (c :: rest)

/-- §7: `A<NOT IDENTICAL TO><ALPHA>.`, the Korean word `hangugeo`, the Japanese word `nihongo`,
and U+233B4 (a Chinese character) preceded by the byte order mark. -/
theorem rfc3629_examples :
    decodeAll 8 [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] = some [0x41, 0x2262, 0x0391, 0x2E] ∧
    decodeAll 4 [0xED, 0x95, 0x9C, 0xEA, 0xB5, 0xAD, 0xEC, 0x96, 0xB4] =
      some [0xD55C, 0xAD6D, 0xC5B4] ∧
    decodeAll 4 [0xE6, 0x97, 0xA5, 0xE6, 0x9C, 0xAC, 0xE8, 0xAA, 0x9E] =
      some [0x65E5, 0x672C, 0x8A9E] ∧
    decodeAll 3 [0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4] = some [0xFEFF, 0x233B4] := by decide

theorem folly_examples :
    utf8ToCodePoint [0xF0, 0xA3, 0x8E, 0xB4] = some (0x233B4, 4) ∧
    utf8ToCodePoint [0xE2, 0x89, 0xA2] = some (0x2262, 3) ∧
    toUtf8 0x233B4 = [0xF0, 0xA3, 0x8E, 0xB4] ∧ toUtf8 0x2262 = [0xE2, 0x89, 0xA2] := by decide

/-- §10's examples of invalid sequences (overlong `C0 80`, a surrogate), a code point above
U+10FFFF, a truncated sequence, a five-byte lead and a lone continuation byte. -/
theorem rejections :
    utf8ToCodePoint [0xC0, 0x80] = none ∧ utf8ToCodePoint [0xED, 0xA1, 0x8C] = none ∧
    utf8ToCodePoint [0xF4, 0x90, 0x80, 0x80] = none ∧ utf8ToCodePoint [0xE2, 0x82] = none ∧
    utf8ToCodePoint [0xF8, 0x88, 0x80, 0x80, 0x80] = none ∧ utf8ToCodePoint [0x80] = none ∧
    utf8ToCodePointSkip [0xC0, 0x80] = some (0xFFFD, 1) := by decide

end FollyCodecTest.Utf8
