/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.MLKEM.Compression
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.PublicKey.MLKEM

-- The rational 4/7 is in [1/2, 3/2), so the compressed coefficient is 1.
private theorem compress_two : (coefficientCompression 7 1).1 2 = 1 := by
  simpa only [Int.cast_one] using
    compress_eq_of_mem_Ico (q := 7) (d := 1) (x := 2) (k := 1) (by
      norm_num [Set.mem_Ico, show (2 : ZMod 7).val = 2 by decide])

-- The rational 12/7 rounds to 2, whose residue modulo 2 is 0.
private theorem compress_six : (coefficientCompression 7 1).1 6 = 0 := by
  calc
    _ = ((2 : ℤ) : ZMod (2 ^ 1)) := compress_eq_of_mem_Ico (k := 2) (by
      norm_num [Set.mem_Ico, show (6 : ZMod 7).val = 6 by decide])
    _ = 0 := by decide

-- Compute the one-bit outputs directly from the rounding intervals, not the one-bit lemma.
private theorem decompress_zero : (coefficientCompression 7 1).2 0 = 0 := by
  simpa only [Int.cast_zero] using
    decompress_eq_of_mem_Ico (q := 7) (d := 1) (y := 0) (k := 0) (by
      norm_num [Set.mem_Ico, ZMod.val_zero])

private theorem decompress_one : (coefficientCompression 7 1).2 1 = 4 := by
  -- 7/2 is exactly the lower endpoint of the interval that rounds to 4.
  simpa only [Int.cast_ofNat] using
    decompress_eq_of_mem_Ico (q := 7) (d := 1) (y := 1) (k := 4) (by
      norm_num [Set.mem_Ico, show (1 : ZMod 2).val = 1 by decide])

-- At width zero, 6/7 rounds to 1, whose residue modulo 1 is zero.
example : (coefficientCompression 7 0).1 6 = 0 := by
  calc
    _ = ((1 : ℤ) : ZMod (2 ^ 0)) := compress_eq_of_mem_Ico (q := 7) (d := 0) (k := 1) (by
      norm_num [Set.mem_Ico, show (6 : ZMod 7).val = 6 by decide])
    _ = 0 := by decide

example : (coefficientCompression 7 0).2 0 = 0 := by
  simpa only [Int.cast_zero] using
    decompress_eq_of_mem_Ico (q := 7) (d := 0) (y := 0) (k := 0) (by
      norm_num [Set.mem_Ico, ZMod.val_zero])

open Polynomial

private noncomputable def canonicalFixture : (ZMod 7)[X] := C 2 + C 6 * X

private theorem fixtureMonic : (X ^ 2 + 1 : (ZMod 7)[X]).Monic := by
  simpa only [C_1] using monic_X_pow_add_C (1 : ZMod 7) (n := 2) (by decide)

-- The supplied representative is 1 + 6X - X^2, which reduces to 2 + 6X modulo X^2 + 1.
-- The reduced constant rounds to 1; the unreduced constant would round to 0.
example : compressPolynomial 1 (n := 2) (by decide)
    (AdjoinRoot.mk _ (canonicalFixture - (X ^ 2 + 1))) = (![1, 0] : Fin 2 → ZMod (2 ^ 1)) := by
  have hclass : AdjoinRoot.mk (X ^ 2 + 1) (canonicalFixture - (X ^ 2 + 1)) =
      AdjoinRoot.mk (X ^ 2 + 1) canonicalFixture := by
    rw [map_sub, AdjoinRoot.mk_self, sub_zero]
  have hrem : canonicalFixture %ₘ (X ^ 2 + 1) = canonicalFixture := by
    have : Fact (1 < 7) := ⟨by decide⟩
    apply (modByMonic_eq_self_iff fixtureMonic).2
    rw [show (X ^ 2 + 1 : (ZMod 7)[X]).degree = (2 : ℕ) by
      simpa only [C_1] using degree_X_pow_add_C (n := 2) (by decide) (1 : ZMod 7)]
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ ?_
    simp only [canonicalFixture, coeff_add, coeff_C_mul, coeff_X, coeff_C, show m ≠ 0 by omega,
      show 1 ≠ m by omega, ite_false, mul_zero, add_zero]
  funext i
  rw [hclass, compressPolynomial_mk_apply, hrem]
  fin_cases i
  · change (coefficientCompression 7 1).1 (canonicalFixture.coeff 0) = 1
    simpa [canonicalFixture, coeff_add, coeff_C_mul] using compress_two
  · change (coefficientCompression 7 1).1 (canonicalFixture.coeff 1) = 0
    simpa [canonicalFixture, coeff_add, coeff_C_mul] using compress_six

-- The independent scalar values give the canonical decoded polynomial 4 + 0X.
example : AdjoinRoot.modByMonicHom fixtureMonic
    (decompressPolynomial 1 (![1, 0] : Fin 2 → ZMod (2 ^ 1))) = C (4 : ZMod 7) := by
  rw [modByMonicHom_decompressPolynomial 1 (by decide), Fin.sum_univ_two]
  change monomial 0 ((coefficientCompression 7 1).2 1) +
    monomial 1 ((coefficientCompression 7 1).2 0) = _
  simp [decompress_one, decompress_zero]

-- Client use at the standardized modulus: the tie 3329/2 rounds to 1665.
example : (coefficientCompression 3329 1).2 1 = 1665 := by
  exact (decompress_one_bit 3329).2

end Cslib.Crypto.PublicKey.MLKEM
