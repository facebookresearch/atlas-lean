/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 9562: UUID layout and string form

An executable reading of RFC 9562 (May 2024) sections 4, 4.1, 4.2 and 5.4, written from the RFC
text alone.

* Section 4: a UUID is 128 bits; bits are numbered 0 (most significant) to 127, octets 0 to 15,
  most significant first. `Uuid` is `BitVec 128` and RFC bit `k` is `getMsbD k`.
* Section 4.1: the variant field of this specification is `10`: bits 64 and 65 are 1 and 0.
* Section 4.2: the version is the most significant 4 bits of octet 6, bits 48 to 51.
* Section 5.4: UUIDv4 is `random_a` (bits 0-47), `ver` = 4 (48-51), `random_b` (52-63),
  `var` = `10` (64-65), `random_c` (66-127): 122 random bits.
* Section 4: the string form is the "hex-and-dash" ABNF `8-4-4-4-12` hex digits, uppercase,
  lowercase or mixed case.
-/

set_option autoImplicit false

namespace Rfc9562

/-- A UUID: 128 bits (section 4). -/
abbrev Uuid := BitVec 128

/-- RFC bit `k`, where bit 0 is the most significant bit (section 4). Meaningful for `k < 128`. -/
def bit (u : Uuid) (k : Nat) : Bool := u.getMsbD k

/-- Section 4.1, row 2 of Table 1: bits 64 and 65 are 1 and 0. -/
def variantIsRfc (u : Uuid) : Bool := bit u 64 && !bit u 65

/-- Section 4.2: the version number, read from bits 48 (most significant) to 51. -/
def version (u : Uuid) : Nat :=
  8 * (bit u 48).toNat + 4 * (bit u 49).toNat + 2 * (bit u 50).toNat + (bit u 51).toNat

/-- Section 5.4: a UUIDv4 has version 4 and the variant of this specification. -/
def isV4 (u : Uuid) : Bool := variantIsRfc u && version u == 4

/-- The bit positions section 5.4 fixes for UUIDv4 (`ver` and `var`); all others are random. -/
def isFixedV4 (k : Nat) : Bool := (48 ≤ k && k ≤ 51) || k == 64 || k == 65

/-- The random bit positions of a UUIDv4: `random_a`, `random_b` and `random_c`. -/
def randomPositions : List Nat := (List.range 128).filter (fun k => !isFixedV4 k)

/-- Section 5.4: a UUIDv4 carries 122 random bits. -/
theorem randomPositions_length : randomPositions.length = 122 := by decide

/-- Octet `i` (0 to 15), most significant first (section 4, network byte order). Meaningful for
`i < 16`; larger `i` aliases octet 15 through natural subtraction. -/
def octet (u : Uuid) (i : Nat) : Nat := (u.toNat / 2 ^ (8 * (15 - i))) % 256

/-- A hex digit (`d < 16`) as an uppercase character; the ABNF allows either case on output. -/
def hexChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (55 + d)

/-- `hexOctet = HEXDIG HEXDIG` for one octet. -/
def hexOctet (o : Nat) : List Char := [hexChar (o / 16), hexChar (o % 16)]

/-- The section 4 string form, `4hexOctet "-" 2hexOctet "-" 2hexOctet "-" 2hexOctet "-"
6hexOctet`, uppercase. -/
def toHexDash (u : Uuid) : List Char :=
  let g (a b : Nat) := ((List.range (b - a)).map (fun j => hexOctet (octet u (a + j)))).flatten
  g 0 4 ++ ['-'] ++ g 4 6 ++ ['-'] ++ g 6 8 ++ ['-'] ++ g 8 10 ++ ['-'] ++ g 10 16

/-- `HEXDIG`, case-insensitive (section 4 cites RFC 5234 section 2.3). -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- Read a run of hex digits, most significant first. -/
def hexRun : List Char → Option Nat
  | [] => some 0
  | cs => cs.foldlM (fun acc c => (hexVal c).map (fun d => acc * 16 + d)) 0

/-- Parse the section 4 ABNF: exactly 36 characters, dashes at 8, 13, 18 and 23, hex digits
elsewhere (any case). -/
def parseHexDash (s : List Char) : Option Uuid :=
  if s.length = 36 ∧ s[8]? = some '-' ∧ s[13]? = some '-' ∧ s[18]? = some '-' ∧
      s[23]? = some '-' then
    let digits := s.filter (fun c => c != '-')
    if digits.length = 32 then (hexRun digits).map (fun n => BitVec.ofNat 128 n) else none
  else none

end Rfc9562
