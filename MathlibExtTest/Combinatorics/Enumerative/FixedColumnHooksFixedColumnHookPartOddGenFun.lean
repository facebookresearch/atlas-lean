/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartOddGenFun
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regression tests for odd partitions with a fixed column hook

The tests exercise both column parities, nonconstant Gaussian binomial factors, and
a nonzero fixed-hook shift, as well as the smallest corrected instances.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 8 (`integers-2025-A28-thm-8`), corrected per its proof.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartOddGenFun

open PowerSeries MathlibExt MetaMathlibExt

private theorem coeff_inv_of_mul (n : ℕ) (f g r : ℚ⟦X⟧)
    (hf : constantCoeff f ≠ 0) (hfg : f * g = 1 + X ^ (n + 1) * r) :
    coeff n f⁻¹ = coeff n g := by
  have h := congrArg (fun p => coeff n (f⁻¹ * p)) hfg
  simp only [mul_add, ← mul_assoc, PowerSeries.inv_mul_cancel f hf, one_mul, mul_one] at h
  rw [mul_comm f⁻¹ (X ^ (n + 1)), mul_assoc, map_add, coeff_X_pow_mul'] at h
  simpa using h.symm

private theorem coeff_inv_two (f : ℚ⟦X⟧) (h0 : constantCoeff f = 1) :
    coeff 2 f⁻¹ = coeff 1 f * coeff 1 f - coeff 2 f := by
  have h1 := coeff_inv 1 f
  norm_num [h0, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inv] at h1
  have h2 := coeff_inv 2 f
  norm_num [h0, h1, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inv] at h2
  rw [h2]
  ring

private theorem coeff_inv_qPoch_zero (r : ℕ) :
    coeff 0 (qPochFin ((X : ℚ⟦X⟧) ^ 2) r)⁻¹ = 1 := by
  simp [qPochFin, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

private theorem odd_upper_coeff :
    coeff 8 (qPochFin ((X : ℚ⟦X⟧) ^ 2) 4)⁻¹ = 5 := by
  have h := coeff_inv_of_mul 8 (qPochFin (X ^ 2) 4)
    (1 + X ^ 2 + 2 * X ^ 4 + 3 * X ^ 6 + 5 * X ^ 8)
    (-6 * X - 3 * X ^ 3 + 4 * X ^ 5 + 5 * X ^ 7 + 8 * X ^ 9 - 2 * X ^ 11 -
      4 * X ^ 13 - 6 * X ^ 15 - 2 * X ^ 17 + 5 * X ^ 19)
    (by simp [qPochFin]) (by
      simp only [qPochFin, Finset.prod_range_succ, Finset.prod_range_zero]
      ring)
  conv at h => rhs; norm_num [coeff_mul_X_pow', coeff_zero_eq_constantCoeff_apply, coeff_X]
  exact h

private theorem even_upper_coeff :
    coeff 10 (qPochFin ((X : ℚ⟦X⟧) ^ 2) 3 * (1 - X))⁻¹ = 16 := by
  have h := coeff_inv_of_mul 10 (qPochFin (X ^ 2) 3 * (1 - X))
    (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 7 * X ^ 6 +
      7 * X ^ 7 + 11 * X ^ 8 + 11 * X ^ 9 + 16 * X ^ 10)
    (-16 - 7 * X + 16 * X ^ 2 - X ^ 3 + 16 * X ^ 4 + 5 * X ^ 5 + 6 * X ^ 7 -
      16 * X ^ 8 + X ^ 9 - 16 * X ^ 10 - 5 * X ^ 11 + 16 * X ^ 12)
    (by simp [qPochFin]) (by
      simp only [qPochFin, Finset.prod_range_succ, Finset.prod_range_zero]
      ring)
  conv at h => rhs; norm_num [coeff_mul_X_pow', coeff_zero_eq_constantCoeff_apply, coeff_X]
  exact h

public section

/-- The corrected odd-column formula counts the partition with sole part three. -/
theorem odd_column_count :
    ((Nat.Partition.odds 3).filter (fun p =>
      ((Finset.Icc 1 3).filter (fun s =>
        IsFixedColumnHook p 3 s 0 ∧ partitionRowLen p s = 3)).Nonempty)).card = 1 := by
  have ho : Odd 3 := ⟨1, rfl⟩
  have h := fixedColumnHook_part_odd_genFun 3 3 3 0 (by norm_num) (by norm_num)
    ho (by norm_num)
  dsimp only at h
  norm_num [ho, Finset.sum_range_succ, Finset.prod_range_succ, coeff_X_pow_mul',
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inv] at h
  exact_mod_cast h

/-- The corrected even-column formula counts the partition with two parts of size three. -/
theorem even_column_count :
    ((Nat.Partition.odds 6).filter (fun p =>
      ((Finset.Icc 1 6).filter (fun s =>
        IsFixedColumnHook p 2 s 0 ∧ partitionRowLen p s = 3)).Nonempty)).card = 1 := by
  have ho : ¬ Odd 2 := by decide
  have h := fixedColumnHook_part_odd_genFun 6 2 3 0 (by norm_num) (by norm_num)
    ⟨1, rfl⟩ (by norm_num)
  dsimp only at h
  norm_num [ho, Finset.sum_range_succ, Finset.prod_range_succ, coeff_X_pow_mul',
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, qPochFin] at h
  exact_mod_cast h

/-- The odd-column formula counts seven partitions with a hook arising from a part of size five. -/
theorem odd_column_count_nontrivial :
    ((Nat.Partition.odds 33).filter (fun p =>
      ((Finset.Icc 1 33).filter (fun s =>
        IsFixedColumnHook p 1 s 0 ∧ partitionRowLen p s = 5)).Nonempty)).card = 7 := by
  have hc2 : coeff 2 (qPochFin ((X : ℚ⟦X⟧) ^ 2) 5)⁻¹ = 1 := by
    rw [coeff_inv_two _ (by simp [qPochFin])]
    norm_num [qPochFin, Finset.prod_range_succ, ← pow_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, coeff_X]
  have hg : (1 + (X : ℚ⟦X⟧) ^ 2 * (1 + X ^ 2)) = 1 + X ^ 2 + X ^ 4 := by ring
  have ho : Odd 1 := ⟨0, rfl⟩
  have h := fixedColumnHook_part_odd_genFun 33 1 5 0 (by norm_num) (by norm_num)
    ⟨2, rfl⟩ (by norm_num)
  dsimp only at h
  conv at h =>
    rhs
    norm_num [ho, Finset.sum_range_succ, Finset.prod_range_succ, mul_assoc,
      coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
    norm_num [gaussBinom]
  conv at h =>
    rhs
    rw [hg]
    norm_num [mul_add, coeff_mul_X_pow', odd_upper_coeff, hc2, coeff_inv_qPoch_zero]
  exact_mod_cast h

/-- The even-column formula counts nineteen partitions with a hook arising from a part of
size five. -/
theorem even_column_count_nontrivial :
    ((Nat.Partition.odds 30).filter (fun p =>
      ((Finset.Icc 1 30).filter (fun s =>
        IsFixedColumnHook p 2 s 0 ∧ partitionRowLen p s = 5)).Nonempty)).card = 19 := by
  have hc2 : coeff 2 (qPochFin ((X : ℚ⟦X⟧) ^ 2) 4 * (1 - X))⁻¹ = 2 := by
    rw [coeff_inv_two _ (by simp [qPochFin])]
    norm_num [qPochFin, Finset.prod_range_succ, ← pow_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, coeff_X]
  have ho : ¬ Odd 2 := by decide
  have h := fixedColumnHook_part_odd_genFun 30 2 5 0 (by norm_num) (by norm_num)
    ⟨2, rfl⟩ (by norm_num)
  dsimp only at h
  conv at h =>
    rhs
    norm_num [ho, Finset.sum_range_succ, Finset.prod_range_succ, mul_assoc,
      coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
    norm_num [gaussBinom]
  conv at h =>
    rhs
    simp only [← mul_assoc, ← PowerSeries.mul_inv_rev]
    simp only [mul_add, map_add, mul_one, coeff_mul_X_pow', even_upper_coeff, hc2]
    norm_num [qPochFin]
  exact_mod_cast h

/-- A shift of four gives two partitions with a hook arising from a part of size five. -/
theorem shifted_column_count :
    ((Nat.Partition.odds 13).filter (fun p =>
      ((Finset.Icc 1 13).filter (fun s =>
        IsFixedColumnHook p 1 s 4 ∧ partitionRowLen p s = 5)).Nonempty)).card = 2 := by
  have hc2 : coeff 2 (qPochFin ((X : ℚ⟦X⟧) ^ 2) 1)⁻¹ = 1 := by
    rw [coeff_inv_two _ (by simp [qPochFin])]
    norm_num [qPochFin, Finset.prod_range_succ, ← pow_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, coeff_X]
  have hg : (1 + (X : ℚ⟦X⟧) ^ 2 * (1 + X ^ 2)) = 1 + X ^ 2 + X ^ 4 := by ring
  have ho : Odd 1 := ⟨0, rfl⟩
  have h := fixedColumnHook_part_odd_genFun 13 1 5 4 (by norm_num) (by norm_num)
    ⟨2, rfl⟩ (by norm_num)
  dsimp only at h
  conv at h =>
    rhs
    norm_num [ho, Finset.sum_range_succ, Finset.prod_range_succ, mul_assoc,
      coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
    norm_num [gaussBinom]
  conv at h =>
    rhs
    rw [hg]
    norm_num [mul_add, coeff_mul_X_pow', odd_upper_coeff, hc2, coeff_inv_qPoch_zero]
  exact_mod_cast h

end

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartOddGenFun
