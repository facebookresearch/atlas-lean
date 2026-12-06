/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Monotone matrices are exactly the inverse-nonnegative matrices

An invertible real square matrix `M` is monotone in Collatz's sense (`M v ≤ 0` entrywise implies
`v ≤ 0` entrywise) if and only if its inverse has nonnegative entries.

## Main results

* `Matrix.mulVec_nonpos_imp_nonpos_iff_inv_nonneg`
-/

@[expose] public section

open Matrix Finset

namespace Matrix

/-- For `M` with unit determinant, `(∀ v, M *ᵥ v ≤ 0 → v ≤ 0)` (entrywise) if and only if
`0 ≤ M⁻¹ i j` for all `i`, `j`. -/
theorem mulVec_nonpos_imp_nonpos_iff_inv_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) :
    (∀ v : Fin n → ℝ, (∀ i, M.mulVec v i ≤ 0) → (∀ i, v i ≤ 0)) ↔
    (∀ i j, (0 : ℝ) ≤ M⁻¹ i j) := by
  constructor
  · intro h i j
    have key : ∀ k, M.mulVec (fun l => -(M⁻¹ l j)) k ≤ 0 := by
      intro k
      simp only [mulVec, dotProduct]
      have : ∑ x : Fin n, M k x * -(M⁻¹ x j) = -(∑ x : Fin n, M k x * M⁻¹ x j) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      rw [this]
      apply neg_nonpos.mpr
      have hmm : (M * M⁻¹) k j = (1 : Matrix (Fin n) (Fin n) ℝ) k j := by
        rw [mul_nonsing_inv M hM]
      simp only [Matrix.mul_apply] at hmm
      rw [hmm]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hvi := h _ key i
    linarith
  · intro hInv v hv i
    have heq : v = M⁻¹.mulVec (M.mulVec v) := by
      rw [mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]
    have : v i = (M⁻¹.mulVec (M.mulVec v)) i := congr_fun heq i
    rw [this]
    simp only [mulVec, dotProduct]
    apply Finset.sum_nonpos
    intro k _
    exact mul_nonpos_of_nonneg_of_nonpos (hInv i k) (hv k)

end Matrix
