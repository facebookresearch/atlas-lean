/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.CrcRegisterCorrectness

@[expose] public section

/-! # Tests for the CRC shift register

Check values from the CRC catalogue for reflected CRCs of widths 8, 16 and 5 (the 5-bit register
takes whole octets), the register computing remainders modulo the CRC-3 generator
`g = X^3 + X + 1` (reflected generator `6`), the bridge to `encode` for CRC-8, and the hypotheses
of the correctness theorems failing.
-/

namespace RfcCsumTest.CrcRegister

open Polynomial RfcCsum.CRC Cslib.CodingTheory.CRC

/-- The octets of "123456789", the CRC catalogue's check input. -/
def check9 : List UInt8 := [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]

/-- CRC-8/MAXIM-DOW: generator `0x31`, reflected `0x8C`; no preset, no final XOR. -/
example : crcReg 0x8C 0 check9 = 0xA1 := by decide +kernel

/-- CRC-16/ARC: generator `0x8005`, reflected `0xA001`; no preset, no final XOR. -/
example : crcReg 0xA001 0 check9 = 0xBB3D := by decide +kernel

/-- CRC-5/USB: generator `0x05`, reflected `0x14`, preset and final XOR `0x1F`. Every octet
reaches above the 5-bit register. -/
example : 0x1F ^^^ crcReg 0x14 0x1F check9 = 0x19 := by decide +kernel

/-! ## Remainders modulo the CRC-3 generator -/

/-- The reflected CRC-3 generator `6 = 110₂` stands for `X + 1`, so the generator is
`X^3 + X + 1`. -/
theorem regPoly_three_six : regPoly 3 6 = X + 1 := by
  simp [regPoly]

/-- The register `1` holds `X^2`, and one step computes `X^3 mod g = X + 1`, the remainder that
`CRCTests.X_pow_three_mod_g` computes by polynomial division. -/
example : (X ^ 3 : (ZMod 2)[X]) % (X ^ 3 + X + 1) = X + 1 := by
  have h := regPoly_crcBits (r := 3) (P := 6) (c := 1) (by decide) (by decide) 1
  rw [show crcBits 6 1 1 = 6 by decide, regPoly_three_six,
    show regPoly 3 1 = X ^ 2 by simp [regPoly]] at h
  rw [h, ← add_assoc, pow_one, ← pow_succ']

/-- Two steps compute `X^4 mod g = X^2 + X`. -/
example : (X ^ 4 : (ZMod 2)[X]) % (X ^ 3 + X + 1) = X ^ 2 + X := by
  have h := regPoly_crcBits (r := 3) (P := 6) (c := 1) (by decide) (by decide) 2
  rw [show crcBits 6 2 1 = 3 by decide, regPoly_three_six,
    show regPoly 3 1 = X ^ 2 by simp [regPoly], show regPoly 3 3 = X ^ 2 + X by simp [regPoly],
    ← pow_add, ← add_assoc] at h
  exact h.symm

/-- A 3-bit register takes a whole octet: octet `8`, whose only set bit lies above the register,
computes `X^7 mod g = 1`, since `X` has order 7 modulo the primitive generator `X^3 + X + 1`. -/
example : (X ^ 7 : (ZMod 2)[X]) % (X ^ 3 + X + 1) = 1 := by
  have h := regPoly_crcByte (r := 3) (P := 6) (c := 0) (by decide) (by decide) 8
  rw [show crcByte 6 0 8 = 4 by decide, regPoly_three_six, regPoly_zero, mul_zero, zero_add,
    show regPoly 3 4 = 1 by simp [regPoly],
    show regPoly 8 (8 : UInt8).toNat = X ^ 4 by simp [regPoly], ← pow_add, ← add_assoc] at h
  exact h.symm

/-! ## The bridge to `encode` -/

/-- The CRC-8/MAXIM-DOW generator is `X^8 + X^5 + X^4 + 1`. -/
theorem X_pow_eight_add_regPoly_8C : X ^ 8 + regPoly 8 0x8C = X ^ 8 + X ^ 5 + X ^ 4 + 1 := by
  simp [regPoly]
  ring

/-- The CRC-8/MAXIM-DOW codeword of "123456789" is the message followed by the check value. -/
example : encode (X ^ 8 + X ^ 5 + X ^ 4 + 1) (bytesPoly check9) =
    bytesPoly check9 * X ^ 8 + regPoly 8 0xA1 := by
  rw [← X_pow_eight_add_regPoly_8C, encode_bytesPoly (by decide),
    show crcReg 0x8C 0 check9 = 0xA1 by decide +kernel]

/-- The receiver's check: the generator divides the message followed by the check value. -/
example : X ^ 8 + X ^ 5 + X ^ 4 + 1 ∣ bytesPoly check9 * X ^ 8 + regPoly 8 0xA1 := by
  rw [← X_pow_eight_add_regPoly_8C, ← show crcReg 0x8C 0 check9 = 0xA1 by decide +kernel,
    ← encode_bytesPoly (by decide)]
  exact dvd_encode _ _

/-! ## The hypotheses are needed -/

/-- A register value out of range: bit 3 of `8` lies outside a 3-bit register, so the register
polynomial is `0`, but the step moves the bit into the register. -/
example : regPoly 3 (crcBit 6 8) ≠ X * regPoly 3 8 % (X ^ 3 + regPoly 3 6) := by
  rw [show crcBit 6 8 = 4 by decide]
  simp [regPoly]

/-- A generator out of range: `14 = 8 + 6` stands for the same generator as `6`, but its bit 3
leaves the register out of range, and two steps from `1` disagree with the remainder. -/
example : regPoly 3 (crcBits 14 2 1) ≠ X ^ 2 * regPoly 3 1 % (X ^ 3 + regPoly 3 14) := by
  rw [show regPoly 3 14 = regPoly 3 6 by simp [regPoly],
    ← regPoly_crcBits (r := 3) (P := 6) (c := 1) (by decide) (by decide) 2,
    show crcBits 14 2 1 = 7 by decide, show crcBits 6 2 1 = 3 by decide]
  intro h
  have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  simp [coeff_regPoly, show Nat.testBit 7 2 = true by decide,
    show Nat.testBit 3 2 = false by decide] at this

end RfcCsumTest.CrcRegister
