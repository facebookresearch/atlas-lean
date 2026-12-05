/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Value

/-!
# Base64 (RFC 4648 Section 4) for Byte Sequences

RFC 9651 Section 4.2.7 step 7 base64-decodes the content "synthesizing padding if necessary";
parsers SHOULD NOT fail when `=` padding is absent or when pad bits are non-zero, and MUST fail
on characters outside the alphabet (RFC 4648 Sections 3.1, 3.3). `rfcB64Decode` is that
recommended behavior: pad to a multiple of four, accept only well-formed final quanta (`xx==`,
`xxx=`), ignore pad bits. Section 4.1.8 serializes with padding and zero pad bits (`b64Encode`).
-/

namespace StructuredFields

/-- RFC 4648 Table 1. -/
def b64Val (c : UInt8) : Option UInt8 :=
  if isUcAlpha c then some (c - 0x41)
  else if isLcAlpha c then some (c - 0x61 + 26)
  else if isDigit c then some (c - 0x30 + 52)
  else if c == 0x2b then some 62
  else if c == 0x2f then some 63
  else none

/-- The padding character `=`. -/
def b64Pad : UInt8 := 0x3d

/-- Decode padded quanta; `=` may only end the last quantum. Pad bits are ignored. -/
def decodeQuanta : Bytes → Option Bytes
  | a :: b :: c :: d :: rest =>
    if c == b64Pad && d == b64Pad then
      if rest.isEmpty then
        match b64Val a, b64Val b with
        | some va, some vb => some [(va <<< 2) ||| (vb >>> 4)]
        | _, _ => none
      else none
    else if d == b64Pad then
      if rest.isEmpty then
        match b64Val a, b64Val b, b64Val c with
        | some va, some vb, some vc => some [(va <<< 2) ||| (vb >>> 4), (vb <<< 4) ||| (vc >>> 2)]
        | _, _, _ => none
      else none
    else
      match b64Val a, b64Val b, b64Val c, b64Val d with
      | some va, some vb, some vc, some vd =>
        (decodeQuanta rest).map fun r =>
          ((va <<< 2) ||| (vb >>> 4)) :: ((vb <<< 4) ||| (vc >>> 2)) :: ((vc <<< 6) ||| vd) :: r
      | _, _, _, _ => none
  | [] => some []
  | _ => none

/-- Section 4.2.7 step 7 with the recommended recipient behavior: synthesize missing padding
(a length of 1 mod 4 cannot be padded into a quantum) and ignore non-zero pad bits. -/
def rfcB64Decode (s : Bytes) : Option Bytes :=
  if s.length % 4 == 1 then none
  else decodeQuanta (s ++ List.replicate ((4 - s.length % 4) % 4) b64Pad)

/-- The base64 alphabet of RFC 4648 Section 4. -/
def b64Alphabet : Bytes := octets "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/-- The base64 character of a 6-bit value. -/
def b64Char (v : UInt8) : UInt8 := b64Alphabet.getD v.toNat b64Pad

/-- RFC 4648 Section 4 encoding with `=` padding and zero pad bits (Section 4.1.8). -/
def b64Encode : Bytes → Bytes
  | [] => []
  | [x] => [b64Char (x >>> 2), b64Char ((x &&& 3) <<< 4), b64Pad, b64Pad]
  | [x, y] =>
    [b64Char (x >>> 2), b64Char (((x &&& 3) <<< 4) ||| (y >>> 4)), b64Char ((y &&& 0xf) <<< 2),
      b64Pad]
  | x :: y :: z :: rest =>
    b64Char (x >>> 2) :: b64Char (((x &&& 3) <<< 4) ||| (y >>> 4)) ::
      b64Char (((y &&& 0xf) <<< 2) ||| (z >>> 6)) :: b64Char (z &&& 0x3f) :: b64Encode rest

end StructuredFields
