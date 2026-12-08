/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Value

/-!
# UTF-8 well-formedness (RFC 3629 Section 4)

Display Strings (RFC 9651 Section 4.2.10 step 4.4.1) fail parsing when the decoded octets are
not UTF-8. `utf8Valid` transcribes the RFC 3629 Section 4 ABNF (`UTF8-octets`).
-/

namespace StructuredFields

/-- `UTF8-tail` (RFC 3629 Section 4). -/
def isUtf8Tail (c : UInt8) : Bool := 0x80 ≤ c && c ≤ 0xbf

/-- Whether `lo ≤ c ≤ hi`. -/
def inRange (lo hi c : UInt8) : Bool := lo ≤ c && c ≤ hi

/-- `UTF8-octets = *( UTF8-char )`. -/
def utf8Valid : Bytes → Bool
  | [] => true
  | c :: rest =>
    if c ≤ 0x7f then utf8Valid rest
    else if inRange 0xc2 0xdf c then
      match rest with
      | t :: r => isUtf8Tail t && utf8Valid r
      | [] => false
    else if c == 0xe0 then
      match rest with
      | t1 :: t2 :: r => inRange 0xa0 0xbf t1 && isUtf8Tail t2 && utf8Valid r
      | _ => false
    else if inRange 0xe1 0xec c || inRange 0xee 0xef c then
      match rest with
      | t1 :: t2 :: r => isUtf8Tail t1 && isUtf8Tail t2 && utf8Valid r
      | _ => false
    else if c == 0xed then
      match rest with
      | t1 :: t2 :: r => inRange 0x80 0x9f t1 && isUtf8Tail t2 && utf8Valid r
      | _ => false
    else if c == 0xf0 then
      match rest with
      | t1 :: t2 :: t3 :: r => inRange 0x90 0xbf t1 && isUtf8Tail t2 && isUtf8Tail t3 && utf8Valid r
      | _ => false
    else if inRange 0xf1 0xf3 c then
      match rest with
      | t1 :: t2 :: t3 :: r => isUtf8Tail t1 && isUtf8Tail t2 && isUtf8Tail t3 && utf8Valid r
      | _ => false
    else if c == 0xf4 then
      match rest with
      | t1 :: t2 :: t3 :: r => inRange 0x80 0x8f t1 && isUtf8Tail t2 && isUtf8Tail t3 && utf8Valid r
      | _ => false
    else false

end StructuredFields
