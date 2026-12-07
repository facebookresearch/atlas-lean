/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose

/-!
# Tests for coefficients of block-index OOZ-qMZVs

The examples check empty depth, positive depth, trailing zeros, and an interior gap.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 11 (`integers-2024-A6-prop-11`).
-/

open MetaMathlibExt PowerSeries Finset

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose


example : coeff 0 (oozQMZV []) = 1 ∧ coeff 1 (oozQMZV []) = 0 := by
  have h (N : ℕ) := coeff_oozQMZV_szBlockIndex_eq_sum_choose 0
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) N
  simpa [szBlockIndex, Fintype.piFinset_of_isEmpty,
    show ∀ m : Fin 0 → ℕ, StrictAnti m from fun m i => Fin.elim0 i] using And.intro (h 0) (h 1)

example : coeff 1 (oozQMZV [2]) = 1 := by
  classical
  have hs : {m ∈ (Fintype.piFinset fun _ : Fin 1 => range 2) |
      StrictAnti m ∧ ∀ j, 0 < m j} = {![1]} := by decide +kernel
  have h := coeff_oozQMZV_szBlockIndex_eq_sum_choose 1 (fun _ => 2) (fun _ => 0)
    (fun _ => by decide) 1
  rw [hs] at h
  simpa [List.ofFn_succ, szBlockIndex, Fin.prod_univ_succ,
    coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply] using h

private lemma coeff_one_inverse (m : ℕ) (hm : 2 ≤ m) :
    coeff 1 ((1 - X ^ m : ℚ⟦X⟧)⁻¹) = 0 := by
  rw [coeff_inv]
  simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    coeff_zero_eq_constantCoeff_apply, coeff_X_pow,
    show m ≠ 0 by omega, show 1 ≠ m by omega]

example : coeff 3 (oozQMZV [2, 0]) = 2 := by
  classical
  have hs : {m ∈ (Fintype.piFinset fun _ : Fin 1 => range 4) |
      StrictAnti m ∧ ∀ j, 0 < m j} = {![1], ![2], ![3]} := by decide +kernel
  have h := coeff_oozQMZV_szBlockIndex_eq_sum_choose 1 (fun _ => 2) (fun _ => 1)
    (fun _ => by decide) 3
  rw [hs] at h
  have hc : coeff 1 ((1 - X * X : ℚ⟦X⟧)⁻¹) = 0 := by
    simpa only [pow_two] using coeff_one_inverse 2 (by decide)
  norm_num [List.ofFn_succ, szBlockIndex, Fin.prod_univ_succ,
    coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, pow_two, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    hc, coeff_one_inverse, coeff_X, mul_assoc] at h
  exact h

example : coeff 2 (oozQMZV [2, 1]) = 1 := by
  classical
  have hs : {m ∈ (Fintype.piFinset fun _ : Fin 2 => range 3) |
      StrictAnti m ∧ ∀ j, 0 < m j} = {![2, 1]} := by decide +kernel
  have h := coeff_oozQMZV_szBlockIndex_eq_sum_choose 2 ![2, 1] (fun _ => 0)
    (by decide) 2
  rw [hs] at h
  simpa [List.ofFn_succ, szBlockIndex, Fin.prod_univ_succ,
    coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, mul_assoc] using h

example : coeff 5 (oozQMZV [1, 0, 2, 0]) = 4 := by
  classical
  have hs : {m ∈ (Fintype.piFinset fun _ : Fin 2 => range 6) |
      StrictAnti m ∧ ∀ j, 0 < m j} =
      {![2, 1], ![3, 1], ![3, 2], ![4, 1], ![4, 2], ![4, 3],
        ![5, 1], ![5, 2], ![5, 3], ![5, 4]} := by decide +kernel
  have h := coeff_oozQMZV_szBlockIndex_eq_sum_choose 2 ![1, 2] (fun _ => 1)
    (by decide) 5
  rw [hs] at h
  have hc : coeff 1 ((1 - X * X : ℚ⟦X⟧)⁻¹) = 0 := by
    simpa only [pow_two] using coeff_one_inverse 2 (by decide)
  norm_num [List.ofFn_succ, szBlockIndex, Fin.prod_univ_succ,
    coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, pow_two, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    hc, coeff_one_inverse, coeff_X, mul_assoc] at h
  exact h

end MathlibExtTest.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose
