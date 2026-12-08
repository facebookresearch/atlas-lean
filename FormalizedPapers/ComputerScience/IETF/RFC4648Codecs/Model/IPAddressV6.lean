/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `folly/IPAddressV6.cpp` from folly (https://github.com/meta/folly), commit `96786bdfde5c1b46b042f9c76879cc908c639599`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-!
# folly `IPAddressV6.cpp`: modified EUI-64 and `ip6.arpa` names

Transcribed from `folly/IPAddressV6.cpp`. Addresses are their
16 octets and names their bytes. `fromInverseArpaName` returns `none` where the C++ throws.
-/

namespace FollyCodec.Model.IPAddressV6


/-- `AddressStorage(MacAddress)`, the storage of `IPAddressV6(LinkLocalTag, MacAddress)`. -/
def linkLocalOfMac : List UInt8 → List UInt8
  | [m0, m1, m2, m3, m4, m5] =>
    [0xfe, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, m0 ^^^ 0x02, m1, m2, 0xff, 0xfe, m3, m4, m5]
  | _ => []

/-- `getMacAddressFromEUI64`. -/
def macFromEui64 (a : List UInt8) : Option (List UInt8) :=
  if a.getD 11 0 = 0xff ∧ a.getD 12 0 = 0xfe then
    some [a.getD 8 0 ^^^ 0x02, a.getD 9 0, a.getD 10 0, a.getD 13 0, a.getD 14 0, a.getD 15 0]
  else none

/-- `isLinkLocal`: `inBinarySubnet({0xfe, 0x80}, 10)`. -/
def isLinkLocal (a : List UInt8) : Bool :=
  decide (a.getD 0 0 = 0xfe) && decide ((a.getD 1 0 &&& 0xc0) = 0x80)

/-- `getMacAddressFromLinkLocal`. -/
def macFromLinkLocal (a : List UInt8) : Option (List UInt8) :=
  if isLinkLocal a then macFromEui64 a else none

/-- The `lut` of `toInverseArpaName`: `0123456789abcdef`. -/
def lut : List UInt8 := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]

/-- `join(".", a)` over single characters. -/
def joinDots : List UInt8 → List UInt8
  | [] => []
  | [c] => [c]
  | c :: rest => c :: 46 :: joinDots rest

/-- `.ip6.arpa`. -/
def arpaSuffix : List UInt8 := [46, 105, 112, 54, 46, 97, 114, 112, 97]

/-- `toInverseArpaName`: for bytes 15 down to 0, `lut[b & 0xf]` then `lut[b >> 4]`. -/
def toInverseArpaName (a : List UInt8) : List UInt8 :=
  joinDots (a.reverse.flatMap (fun b => [lut.getD (b.toNat &&& 0xf) 0, lut.getD (b.toNat >>> 4) 0]))
    ++ arpaSuffix

/-- The value of a hexadecimal digit of either case, as the `IPAddressV6` string constructor
reads it. -/
def hexVal (c : UInt8) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- The address `IPAddressV6(folly::range(ip))` parses from 32 digits grouped by four with
colons: the first digit is the high nibble of octet 0. Any other character throws. -/
def parseDigits : List UInt8 → Option (List UInt8)
  | hi :: lo :: rest => do
    let h ← hexVal hi
    let l ← hexVal lo
    let r ← parseDigits rest
    pure (UInt8.ofNat (h * 16 + l) :: r)
  | [] => some []
  | [_] => none

/-- `pieces[k][0]`. An empty piece reads the byte at its position in the name, a `.`, which
the address parser rejects. -/
def firstChar (p : List UInt8) : UInt8 := p.headD 46

/-- `folly::split(sep, piece, pieces)`: empty pieces are kept. -/
def splitBytes (sep : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitBytes sep cs
    else
      match splitBytes sep cs with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- `fromInverseArpaName`: `removeSuffix(".ip6.arpa")` (exact bytes), `split('.')` keeping
empty pieces, exactly 32 pieces, then the first character of each piece, last piece first. -/
def fromInverseArpaName (name : List UInt8) : Option (List UInt8) :=
  if 9 ≤ name.length ∧ name.drop (name.length - 9) = arpaSuffix then
    let pieces := splitBytes 46 (name.take (name.length - 9))
    if pieces.length ≠ 32 then none
    else parseDigits (pieces.reverse.map firstChar)
  else none

end FollyCodec.Model.IPAddressV6
