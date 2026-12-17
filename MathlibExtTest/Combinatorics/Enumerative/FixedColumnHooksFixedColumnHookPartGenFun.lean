/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartGenFun
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regression tests for fixed column hooks arising from a part of size `k`

The tests evaluate the generating function at small instances: the smallest one, a column
index above one with a nonconstant denominator, a negative shift, and a case with two
qualifying partitions that uses a nonconstant Gaussian binomial. A last test uses the general
count with step three, beyond the two steps the source treats.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorems 7 and 8 (`integers-2025-A28-thm-7`, `integers-2025-A28-thm-8`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartGenFun

open PowerSeries MathlibExt MetaMathlibExt

private theorem coeff_inv_of_mul (n : ℕ) (f g r : ℚ⟦X⟧)
    (hf : constantCoeff f ≠ 0) (hfg : f * g = 1 + X ^ (n + 1) * r) :
    coeff n f⁻¹ = coeff n g := by
  have h := congrArg (fun p => coeff n (f⁻¹ * p)) hfg
  simp only [mul_add, ← mul_assoc, PowerSeries.inv_mul_cancel f hf, one_mul, mul_one] at h
  rw [mul_comm f⁻¹ (X ^ (n + 1)), mul_assoc, map_add, coeff_X_pow_mul'] at h
  simpa using h.symm

private theorem coeff_three_inv_one_sub :
    coeff 3 (qPochFin (X : ℚ⟦X⟧) 1)⁻¹ = 1 := by
  have h := coeff_inv_of_mul 3 (qPochFin X 1) (1 + X + X ^ 2 + X ^ 3) (-1)
    (by simp [qPochFin]) (by
      simp only [qPochFin, Finset.prod_range_succ, Finset.prod_range_zero]
      ring)
  conv at h => rhs; norm_num [coeff_X_pow, coeff_X, coeff_one]
  exact h

public section

/-- The formula counts the partition $(1)$ of $1$. -/
theorem single_part_count :
    ((Finset.univ : Finset (Nat.Partition 1)).filter (fun p =>
      ((Finset.Icc 1 1).filter (fun s =>
        IsFixedColumnHook p 1 s 0 ∧ partitionRowLen p s = 1)).Nonempty)).card = 1 := by
  have h := fixedColumnHook_part_genFun 1 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  conv at h =>
    rhs
    norm_num [Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul',
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, qPochFin]
  exact_mod_cast h

/-- In column three, the formula counts the partition $(3)$ of $3$. -/
theorem column_three_count :
    ((Finset.univ : Finset (Nat.Partition 3)).filter (fun p =>
      ((Finset.Icc 1 3).filter (fun s =>
        IsFixedColumnHook p 3 s 0 ∧ partitionRowLen p s = 3)).Nonempty)).card = 1 := by
  have h := fixedColumnHook_part_genFun 3 3 3 0 (by norm_num) (by norm_num) (by norm_num)
  conv at h =>
    rhs
    norm_num [Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul',
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, qPochFin]
  exact_mod_cast h

/-- With the shift $h = -1$, the formula counts the partition $(3, 3, 3)$ of $9$, whose hook in
column two at row three has length two. -/
theorem negative_shift_count :
    ((Finset.univ : Finset (Nat.Partition 9)).filter (fun p =>
      ((Finset.Icc 1 9).filter (fun s =>
        IsFixedColumnHook p 2 s (-1) ∧ partitionRowLen p s = 3)).Nonempty)).card = 1 := by
  have h := fixedColumnHook_part_genFun 9 2 3 (-1) (by norm_num) (by norm_num) (by norm_num)
  conv at h =>
    rhs
    norm_num [Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul',
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, qPochFin, gaussBinom]
  exact_mod_cast h

/-- The formula counts the two partitions $(5, 2)$ and $(2, 2, 2, 1)$ of $7$ that have a
$0$-fixed hook in column one at a row of length two. -/
theorem two_rows_count :
    ((Finset.univ : Finset (Nat.Partition 7)).filter (fun p =>
      ((Finset.Icc 1 7).filter (fun s =>
        IsFixedColumnHook p 1 s 0 ∧ partitionRowLen p s = 2)).Nonempty)).card = 2 := by
  have h := fixedColumnHook_part_genFun 7 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  conv at h =>
    rhs
    norm_num [Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul']
    rw [coeff_three_inv_one_sub]
    norm_num [constantCoeff_inv, qPochFin, gaussBinom]
  exact_mod_cast h

/-- With step three, parts $1, 4, 7, \dots$, the general count finds the partition $(4, 4, 4)$ of
$12$, whose hook in column two at row three has length three. -/
theorem step_three_count :
    ((Finset.univ : Finset (Nat.Partition 12)).filter (fun p =>
      (∀ x ∈ p.parts, x % 3 = 1 % 3) ∧
      ((Finset.Icc 1 12).filter (fun s =>
        IsFixedColumnHook p 2 s 0 ∧ partitionRowLen p s = 4)).Nonempty)).card = 1 := by
  have h := card_fixedColumnHook_part_progression 12 3 2 4 1 0 2 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  conv at h =>
    rhs
    norm_num [Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul',
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, qPochFin]
  exact_mod_cast h

end

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartGenFun
