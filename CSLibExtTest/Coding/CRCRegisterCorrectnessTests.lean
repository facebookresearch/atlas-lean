/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CRCRegisterCorrectness

/-! # Tests for the polynomial interpretation of the reflected CRC register -/

open Polynomial Cslib.CodingTheory.CRC

-- Reflected 110 records X + 1 at width 3. Bits above the selected width are ignored.
example : (regPoly 3 6).coeff 1 = 1 := coeff_regPoly 3 6 1

example : (regPoly 3 8).coeff 3 = 0 := coeff_regPoly 3 8 3

example : regPoly 3 6 = X + 1 := by simp [regPoly]

example : regPoly 3 6 = (if 6 % 2 = 1 then X ^ 2 else 0) + regPoly 2 (6 / 2) :=
  regPoly_succ 2 6

example : regPoly 3 0 = 0 := regPoly_zero 3

example : regPoly 3 (5 ^^^ 3) = regPoly 3 5 + regPoly 3 3 := regPoly_xor 3 5 3

example : (regPoly 3 6).degree < 3 := degree_regPoly_lt 3 6

example : regPoly 4 6 = X * regPoly 3 6 := regPoly_succ_of_lt (r := 3) (by decide)

example : X * regPoly 3 1 = X ^ 3 + regPoly 3 0 := X_mul_regPoly (r := 3) (c := 1) (by decide)

example : (X ^ 3 + regPoly 3 6).degree = 3 := degree_X_pow_add_regPoly 3 6

example : (X ^ 3 + regPoly 3 6).natDegree = 3 := natDegree_X_pow_add_regPoly 3 6

example : (X ^ 3 + regPoly 3 6).Monic := monic_X_pow_add_regPoly 3 6

example : regPoly 3 7 % (X ^ 3 + regPoly 3 6) = regPoly 3 7 := regPoly_mod 3 7 6

-- One step only uses low bits of P at the polynomial boundary, even with P = 14.
example : regPoly 3 (crcBit 14 1) = X * regPoly 3 1 % (X ^ 3 + regPoly 3 14) :=
  regPoly_crcBit (by decide)

example : regPoly 3 (crcBits 6 2 1) = X ^ 2 * regPoly 3 1 % (X ^ 3 + regPoly 3 6) :=
  regPoly_crcBits (by decide) (by decide) 2

example : regPoly 3 (crcBits 6 4 (1 ^^^ 8)) =
    (X ^ 4 * regPoly 3 1 + X ^ 3 * regPoly 4 8) % (X ^ 3 + regPoly 3 6) :=
  regPoly_crcBits_xor (by decide) (by decide) (by decide)

example : regPoly 3 (crcByte 6 1 8) =
    (X ^ 8 * regPoly 3 1 + X ^ 3 * regPoly 8 (8 : UInt8).toNat) % (X ^ 3 + regPoly 3 6) :=
  regPoly_crcByte (by decide) (by decide) 8

example : bytesPoly [] = 0 := bytesPoly_nil

example : bytesPoly [128, 1] = X ^ 8 * regPoly 8 (128 : UInt8).toNat + bytesPoly [1] :=
  bytesPoly_cons 128 [1]

example : bytesPoly ([128] ++ [1]) = X ^ 8 * bytesPoly [128] + bytesPoly [1] :=
  bytesPoly_append [128] [1]

-- The last bit of the first byte and the first bit of the second byte land at degrees 8 and 7.
example : bytesPoly [128, 1] = X ^ 8 + X ^ 7 := by simp [bytesPoly, regPoly]

example : regPoly 3 (crcReg 6 1 [128, 1]) =
    (X ^ 16 * regPoly 3 1 + X ^ 3 * bytesPoly [128, 1]) % (X ^ 3 + regPoly 3 6) :=
  regPoly_crcReg (by decide) (by decide) [128, 1]

example : regPoly 3 (crcReg 6 0 [8]) = bytesPoly [8] * X ^ 3 % (X ^ 3 + regPoly 3 6) :=
  regPoly_crcReg_zero (by decide) [8]

-- CRC-3 with input byte 8 encodes X^4 as X^7 + 1. The nonzero check is stored as register 4.
example : encode ((X : (ZMod 2)[X]) ^ 3 + X + 1) (X ^ 4) = X ^ 7 + 1 := by
  have h := encode_bytesPoly (r := 3) (P := 6) (by decide) [8]
  rw [show regPoly 3 6 = X + 1 by simp [regPoly],
    show bytesPoly [8] = X ^ 4 by simp [bytesPoly, regPoly],
    show crcReg 6 0 [8] = 4 by decide, show regPoly 3 4 = 1 by simp [regPoly],
    ← pow_add, ← add_assoc] at h
  exact h

-- Width zero uses the constant generator 1, so there is no check term.
example : encode (X ^ 0 + regPoly 0 0) (bytesPoly [255]) = bytesPoly [255] := by
  rw [encode_bytesPoly (r := 0) (P := 0) (by decide)]
  simp [regPoly]

-- Without the register bound, bit 3 is ignored by regPoly but shifts into range.
example : regPoly 3 (crcBit 6 8) ≠ X * regPoly 3 8 % (X ^ 3 + regPoly 3 6) := by
  rw [show crcBit 6 8 = 4 by decide]
  simp [regPoly]

-- Without the generator bound, P = 14 and P = 6 represent the same polynomial
-- but differ after two steps. Only the former can feed bit 3 back into the register.
example : regPoly 3 (crcBits 14 2 1) ≠ X ^ 2 * regPoly 3 1 % (X ^ 3 + regPoly 3 14) := by
  rw [show regPoly 3 14 = regPoly 3 6 by simp [regPoly],
    ← regPoly_crcBits (r := 3) (P := 6) (c := 1) (by decide) (by decide) 2,
    show crcBits 14 2 1 = 7 by decide, show crcBits 6 2 1 = 3 by decide]
  intro h
  have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  simp [coeff_regPoly, show Nat.testBit 7 2 = true by decide,
    show Nat.testBit 3 2 = false by decide] at hcoeff
