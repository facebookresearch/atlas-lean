/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `folly/detail/base64_detail/Base64Constants.h`, `folly/detail/base64_detail/Base64Common.h` and `folly/detail/base64_detail/Base64Scalar.h` from folly (https://github.com/meta/folly), commit `96786bdfde5c1b46b042f9c76879cc908c639599`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-!
# folly base64: the scalar path

Transcribed from `folly/detail/base64_detail/Base64Constants.h`, `Base64Common.h` and
`Base64Scalar.h`, at the folly commit named in the credit block above. A pointer range becomes a list; a store into
`uint8_t` or `char` is `UInt8.ofNat` (reduction mod 256); the `int` arithmetic of the C++
expressions is `Nat` arithmetic (no value here is negative or above `2^16`). A decoder returns
`(is_success, written)`, where `written` is every octet the C++ writes, also on failure.
-/

namespace FollyCodec.Model.Base64


/-- `constants::kBase64Charset`. -/
def kBase64Charset : List UInt8 :=
  [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
   89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
   115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 43, 47]

/-- `constants::kBase64URLCharset`. -/
def kBase64URLCharset : List UInt8 :=
  [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
   89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
   115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 45, 95]

/-- `Base64ScalarImpl<isURL>::kCharset[i]`. -/
def cs (isURL : Bool) (i : Nat) : UInt8 :=
  (if isURL then kBase64URLCharset else kBase64Charset).getD i 0

/-- `constants::kDecodeErrorMarker`, read as `uint8_t`. -/
def kErr : Nat := 0xff

/-- `constants::base64DecodeRule` (the table `kBase64DecodeTable`). A byte at or above `0x80`
is a negative `char`, which matches no range, as it would unsigned. -/
def decodeRule (c : UInt8) : Nat :=
  let x := c.toNat
  if 65 ≤ x ∧ x ≤ 90 then x - 65
  else if 97 ≤ x ∧ x ≤ 122 then x - 97 + 26
  else if 48 ≤ x ∧ x ≤ 57 then x - 48 + 26 * 2
  else if x = 43 then 62
  else if x = 47 then 63
  else kErr

/-- `constants::base64URLDecodeRule` (the table `kBase64URLDecodeTable`). -/
def urlDecodeRule (c : UInt8) : Nat :=
  if c.toNat = 45 then 62 else if c.toNat = 95 then 63 else decodeRule c

/-- `Base64ScalarImpl<isURL>::kDecodeTable`. -/
def tbl (isURL : Bool) (c : UInt8) : Nat := if isURL then urlDecodeRule c else decodeRule c

/-- `Base64ScalarImpl<isURL>::encodeTail`: zero, one or two remaining octets. -/
def encodeTail (isURL : Bool) : List UInt8 → List UInt8
  | [] => []
  | [aaab] =>
    let aaa := aaab.toNat >>> 2
    let b00 := aaab.toNat <<< 4 &&& 0x3f
    [cs isURL aaa, cs isURL b00] ++ (if isURL then [] else [61, 61])
  | aaab :: bbcc :: _ =>
    let aaa := aaab.toNat >>> 2
    let bbb := (aaab.toNat <<< 4 ||| bbcc.toNat >>> 4) &&& 0x3f
    let cc0 := bbcc.toNat <<< 2 &&& 0x3f
    [cs isURL aaa, cs isURL bbb, cs isURL cc0] ++ (if isURL then [] else [61])

/-- `Base64ScalarImpl<isURL>::encode` (`base64EncodeScalar`, `base64URLEncodeScalar`). -/
def encode (isURL : Bool) : List UInt8 → List UInt8
  | aaab :: bbcc :: cddd :: rest =>
    let aaa := aaab.toNat >>> 2
    let bbb := (aaab.toNat <<< 4 ||| bbcc.toNat >>> 4) &&& 0x3f
    let ccc := (bbcc.toNat <<< 2 ||| cddd.toNat >>> 6) &&& 0x3f
    let ddd := cddd.toNat &&& 0x3f
    [cs isURL aaa, cs isURL bbb, cs isURL ccc, cs isURL ddd] ++ encode isURL rest
  | rest => encodeTail isURL rest

/-- `base64DecodePack4To3`. -/
def pack (aaa bbb ccc ddd : Nat) : List UInt8 :=
  [UInt8.ofNat (aaa <<< 2 ||| bbb >>> 4), UInt8.ofNat (bbb <<< 4 ||| ccc >>> 2),
   UInt8.ofNat (ccc <<< 6 ||| ddd)]

/-- `Base64ScalarImpl<isURL>::decodeMainLoop`: `fullSteps` groups of four characters. Returns
the error accumulator, the unread input and the octets written. The callers pass at least
`4 * fullSteps` characters (`Relation.Base64.mainLoop_length`), so the last clause is not reached from them. -/
def mainLoop (isURL : Bool) : Nat → List UInt8 → Nat → List UInt8 →
    Nat × List UInt8 × List UInt8
  | n + 1, c0 :: c1 :: c2 :: c3 :: f, acc, o =>
    let aaa := tbl isURL c0
    let bbb := tbl isURL c1
    let ccc := tbl isURL c2
    let ddd := tbl isURL c3
    mainLoop isURL n f (acc ||| (aaa ||| bbb ||| ccc ||| ddd)) (o ++ pack aaa bbb ccc ddd)
  | _, f, acc, o => (acc, f, o)

/-- `base64DecodeTailScalar`: the last four characters, which may end in `==` or `=`. -/
def decodeTail (c0 c1 c2 c3 : UInt8) (acc : Nat) : Nat × List UInt8 :=
  let aaa := decodeRule c0
  let bbb := decodeRule c1
  let o0 := UInt8.ofNat (aaa <<< 2 ||| bbb >>> 4)
  let acc := acc ||| (aaa ||| bbb)
  if c2 = 61 ∧ c3 = 61 then
    (if bbb &&& 0xf ≠ 0 then kErr else acc, [o0])
  else
    let ccc := decodeRule c2
    let o1 := UInt8.ofNat (bbb <<< 4 ||| ccc >>> 2)
    let acc := acc ||| ccc
    if c3 = 61 then
      (if ccc &&& 0x3 ≠ 0 then kErr else acc, [o0, o1])
    else
      let ddd := decodeRule c3
      (acc ||| ddd, [o0, o1, UInt8.ofNat (ccc <<< 6 ||| ddd)])

/-- `base64DecodeScalar`. -/
def decode (s : List UInt8) : Bool × List UInt8 :=
  if s.length = 0 then (true, [])
  else if s.length % 4 ≠ 0 then (false, [])
  else
    match mainLoop false (s.length / 4 - 1) s 0 [] with
    | (acc, [c0, c1, c2, c3], o) =>
      let r := decodeTail c0 c1 c2 c3 acc
      (r.1 != kErr, o ++ r.2)
    | (_, _, o) => (false, o)

/-- `base64URLDecodeStripValidPadding`: only a final group of exactly four characters loses
trailing `=`, at most two. -/
def stripValidPadding (g : List UInt8) : List UInt8 :=
  if g.length ≠ 4 then g
  else
    let g := if g.getLast? = some 61 then g.dropLast else g
    if g.getLast? = some 61 then g.dropLast else g

/-- `base64URLDecodeScalarLast4Bytes`: two to four characters after padding is stripped. No
check of the bits past the last octet. -/
def urlLast (g : List UInt8) (acc : Nat) : Nat × List UInt8 :=
  match stripValidPadding g with
  | c0 :: c1 :: rest =>
    let aaa := urlDecodeRule c0
    let bbb := urlDecodeRule c1
    let o0 := UInt8.ofNat (aaa <<< 2 ||| bbb >>> 4)
    let acc := acc ||| (aaa ||| bbb)
    match rest with
    | [] => (acc, [o0])
    | c2 :: rest =>
      let ccc := urlDecodeRule c2
      let o1 := UInt8.ofNat (bbb <<< 4 ||| ccc >>> 2)
      let acc := acc ||| ccc
      match rest with
      | [] => (acc, [o0, o1])
      | c3 :: _ =>
        let ddd := urlDecodeRule c3
        (acc ||| ddd, [o0, o1, UInt8.ofNat (ccc <<< 6 ||| ddd)])
  | _ => (acc, [])

/-- `base64URLDecodeScalar`. -/
def urlDecode (s : List UInt8) : Bool × List UInt8 :=
  if s.length = 0 then (true, [])
  else
    let fullSteps := s.length / 4 - (if s.length % 4 = 0 then 1 else 0)
    match mainLoop true fullSteps s 0 [] with
    | (acc, f, o) =>
      if f.length < 2 then (false, o)
      else
        let r := urlLast f acc
        (r.1 != kErr, o ++ r.2)

/-- `base64EncodedSize`. -/
def encodedSize (n : Nat) : Nat := (n + 2) / 3 * 4

/-- `base64URLEncodedSize`. -/
def urlEncodedSize (n : Nat) : Nat := n / 3 * 4 + n % 3 + (if n % 3 > 0 then 1 else 0)

/-- `base64PaddingToSubtract`: reads the last two characters. -/
def paddingToSubtract (s : List UInt8) : Nat :=
  let l1 := decide (s.getLast? = some 61)
  let l2 := decide (s.dropLast.getLast? = some 61)
  (if l1 then 1 else 0) + (if l1 && l2 then 1 else 0)

/-- `base64DecodedSize`: the buffer `base64Decode(std::string_view)` allocates. -/
def decodedSize (s : List UInt8) : Nat :=
  if s.length < 4 then 0 else s.length / 4 * 3 - paddingToSubtract s

/-- `base64URLDecodedSize`: the buffer `base64URLDecode(std::string_view)` allocates. -/
def urlDecodedSize (s : List UInt8) : Nat :=
  if s.length < 2 then 0
  else
    (if s.length % 4 = 0 then s.length / 4 * 3 - paddingToSubtract s else s.length / 4 * 3) +
      (if s.length % 4 > 0 then s.length % 4 - 1 else 0)

/-- `base64PHPStrictRemoveWhitespacesScalar`: drops tab, line feed, carriage return and space. -/
def removeWhitespace (s : List UInt8) : List UInt8 :=
  s.filter (fun c => !(decide (c = 9) || decide (c = 10) || decide (c = 13) || decide (c = 32)))

/-- `base64PHPStrictDecode` (low level): the standard decoder on the remaining characters. -/
def phpStrictDecode (s : List UInt8) : Bool × List UInt8 := decode (removeWhitespace s)

end FollyCodec.Model.Base64
