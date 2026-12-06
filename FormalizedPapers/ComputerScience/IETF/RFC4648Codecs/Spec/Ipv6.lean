/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 4291 Appendix A and §2.5.6; RFC 3596 §2.5

Written from the RFC texts. An IPv6 address is its 16 octets. `linkLocal` builds the
link-local address with the modified EUI-64 interface identifier of a 48-bit MAC address;
`reverseName` is the `ip6.arpa` name; `parseReverseName` reads one back, comparing letters
case-insensitively as DNS does (RFC 4343). Names are written without the final dot of the DNS root
label, as folly writes and reads them; the RFC prints its example with it (`…IP6.ARPA.`).
-/

namespace FollyCodec.Spec.Ipv6


/-- RFC 4291 Appendix A: `FF FE` is inserted between the company identifier and the extension
identifier, and the universal/local bit (0x02 of the first octet) is inverted. -/
def modifiedEui64 (m0 m1 m2 m3 m4 m5 : UInt8) : List UInt8 :=
  [m0 ^^^ 0x02, m1, m2, 0xFF, 0xFE, m3, m4, m5]

/-- RFC 4291 §2.5.6: the prefix `fe80::/64` followed by the interface identifier. -/
def linkLocal : List UInt8 → List UInt8
  | [m0, m1, m2, m3, m4, m5] => [0xfe, 0x80, 0, 0, 0, 0, 0, 0] ++ modifiedEui64 m0 m1 m2 m3 m4 m5
  | _ => []

/-- A nibble as a hexadecimal digit, lower case. -/
def hexDigit (n : Nat) : UInt8 := if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

/-- The ASCII bytes of `ip6.arpa`. -/
def ip6arpa : List UInt8 := [105, 112, 54, 46, 97, 114, 112, 97]

/-- RFC 3596 §2.5: the nibbles in reverse order, low-order nibble first, each a hexadecimal
digit followed by a dot, then `ip6.arpa`, without the root label's final dot. -/
def reverseName (addr : List UInt8) : List UInt8 :=
  addr.reverse.flatMap (fun b => [hexDigit (b.toNat % 16), 46, hexDigit (b.toNat / 16), 46]) ++
    ip6arpa

/-- ASCII lower case. -/
def lower (c : UInt8) : UInt8 := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c + 32 else c

/-- The value of a lower-case hexadecimal digit. -/
def hexVal (c : UInt8) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else none

/-- A label of exactly one hexadecimal digit. -/
def nibble : List UInt8 → Option Nat
  | [c] => hexVal c
  | _ => none

/-- The octets from 32 nibbles, low-order nibble first. -/
def octetsOf : List Nat → List UInt8
  | lo :: hi :: rest => octetsOf rest ++ [UInt8.ofNat (hi * 16 + lo)]
  | _ => []

/-- Split at every `sep`, keeping empty pieces. -/
def splitBytes (sep : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitBytes sep cs
    else
      match splitBytes sep cs with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- A name is an `ip6.arpa` name when, compared case-insensitively, it is 32 one-digit labels
followed by the labels `ip6` and `arpa`. A final dot (the root label written out) adds an empty
label, so the absolute form `…ip6.arpa.` is not accepted. -/
def parseReverseName (name : List UInt8) : Option (List UInt8) :=
  let labels := splitBytes 46 (name.map lower)
  if labels.length = 34 ∧ labels.drop 32 = [[105, 112, 54], [97, 114, 112, 97]] then
    match (labels.take 32).mapM nibble with
    | some ns => some (octetsOf ns)
    | none => none
  else none

end FollyCodec.Spec.Ipv6
