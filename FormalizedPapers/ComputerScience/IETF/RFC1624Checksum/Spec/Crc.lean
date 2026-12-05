/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.CrcRegister

/-!
# CRC-32C (RFC 3720 §12.1, Appendix B.4) and CRC-32 (RFC 1952 §8)

Both CRCs are reflected: the register shifts right and bit 0 of each octet enters first. The
register is `RfcCsum.CRC.crcReg poly c bytes` from `Spec.CrcRegister`, the
bit-serial shift register of RFC 1952 §8's `make_crc_table` loop
(`if (c & 1) c = poly ^ (c >> 1); else c = c >> 1;`) applied to every bit;
``Spec.CrcRegisterCorrectness`` proves that it computes the polynomial remainder. The
standard CRCs preset the register to all ones and complement the result.

RFC 3720 §12.1 defines CRC-32C as a polynomial division. `iscsiDigest` transcribes that
definition (bit mapping, complement of the leading 32 bits, multiplication by `x^32`,
remainder, complement, mapping into the digest word) as an independent executable
reading; `RfcCsumTest.Spec` checks both readings on every Appendix B.4 vector. The general
equivalence of the two is not proved here (see `COVERAGE.md`).
-/

namespace RfcCsum.Spec

open RfcCsum.CRC

/-- Bit reversal of a 32-bit value. -/
def rev32 (x : Nat) : Nat :=
  (List.range 32).foldl (fun acc i => if x.testBit i then acc ||| 2 ^ (31 - i) else acc) 0

/-- CRC-32C generator `0x11EDC6F41` (RFC 3720 §12.1) without its `x^32` term, reflected. -/
def poly32C : Nat := 0x82F63B78

/-- CRC-32 generator `0x104C11DB7` without its `x^32` term, reflected; RFC 1952 §8 writes
it as `0xedb88320L`. -/
def poly32 : Nat := 0xEDB88320

theorem poly32C_reflected : rev32 0x1EDC6F41 = poly32C := by decide
theorem poly32_reflected : rev32 0x04C11DB7 = poly32 := by decide

/-- CRC-32C: preset all ones, complement the 32-bit result. -/
def crc32c (bytes : List UInt8) : Nat := 0xFFFFFFFF - crcReg poly32C 0xFFFFFFFF bytes

/-- CRC-32 of RFC 1952 §8: `update_crc(0L, buf, len)` with `c = crc ^ 0xffffffffL` before and
after. -/
def crc32 (bytes : List UInt8) : Nat := 0xFFFFFFFF - crcReg poly32 0xFFFFFFFF bytes

/-- The four digest octets of a reflected CRC value, first octet first: its low octet first
(RFC 3720 §12.1: the `x^31` coefficient is the low bit of the first octet; RFC 1952 §2.1
stores CRC32 least significant octet first). -/
def crcOctets (crc : Nat) : List Nat :=
  [crc % 256, crc / 256 % 256, crc / 65536 % 256, crc / 16777216 % 256]

/-! ## RFC 3720 §12.1 as polynomial division -/

/-- Polynomials over GF(2) as natural numbers (bit `k` is the coefficient of `x^k`):
reduce `a`, of degree below `d + k`, modulo `g` of degree `d`, clearing bits `d + k - 1`
down to `d`. -/
def polyModAux (g d : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => polyModAux g d k (if a.testBit (d + k) then a ^^^ g * 2 ^ k else a)

/-- RFC 3720 §12.1: "bit 7 of the lowest numbered byte is considered the most significant
bit (x^n-1), followed by bit 6 of the lowest numbered byte through bit 0 of the highest
numbered byte (x^0)". RFC bit 7 is the least significant bit of the octet (bit 0 is the
most significant in RFC figures), so octet `i` bit `j` (from the least significant)
becomes the coefficient of `x^(n - 1 - (8 * i + j))`. -/
def pduPoly (bytes : List UInt8) : Nat :=
  let n := 8 * bytes.length
  (List.range bytes.length).foldl (fun acc i =>
    (List.range 8).foldl (fun acc j =>
      if (bytes.getD i 0).toNat.testBit j then acc ||| 2 ^ (n - 1 - (8 * i + j)) else acc) acc) 0

/-- RFC 3720 §12.1, in order: complement the most significant 32 bits, multiply by `x^32`,
divide by `G(x) = 0x11EDC6F41`, complement the 32-bit remainder, and map it into the
digest octets (`x^31` in RFC bit 7 of the first octet, `x^24` in its bit 0, `x^23` in RFC
bit 7 of the second octet, and so on). Complementing the leading 32 coefficients of
`x^32 M(x)` is the XOR of `0xFFFFFFFF * x^n`. -/
def iscsiDigest (bytes : List UInt8) : List Nat :=
  let n := 8 * bytes.length
  let r := polyModAux 0x11EDC6F41 32 n (pduPoly bytes * 2 ^ 32 ^^^ 0xFFFFFFFF * 2 ^ n)
  let crc := r ^^^ 0xFFFFFFFF
  (List.range 4).map fun k =>
    (List.range 8).foldl (fun acc j =>
      if crc.testBit (31 - (8 * k + j)) then acc ||| 2 ^ j else acc) 0

/-- RFC 3720 §12.1: the remainder of a segment extended with its CRC, as a polynomial. -/
def iscsiResidue (bytes : List UInt8) : Nat :=
  let n := 8 * bytes.length
  polyModAux 0x11EDC6F41 32 n (pduPoly bytes * 2 ^ 32 ^^^ 0xFFFFFFFF * 2 ^ n)

end RfcCsum.Spec
