/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.SupervisedPCA
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for supervised principal component analysis by HSIC maximization

Two features over three cells with identity supervision give the feature matrix
`diag(6, 2)`: the trace bound, the leading frame, the HSIC value, gap uniqueness and
positive semidefiniteness below are all exercised on this non-degenerate instance.
-/

namespace DomainsTest.Biology.SupervisedPCA

open Matrix Matrix.SupervisedPCA Domains.Biology.SupervisedPCA

-- Feature-by-cell data with centered, orthogonal rows of squared norms 6 and 2.
private def Xmat : Matrix (Fin 2) (Fin 3) ℝ := !![2, -1, -1; 0, 1, -1]

-- Eigenvalues of the feature matrix in nonincreasing order.
private def evals : Fin 2 → ℝ := ![6, 2]

private theorem hle : 1 ≤ 2 := by norm_num

private theorem hn3 : 1 < 3 := by norm_num

-- The leading 1-frame: the first column of the identity eigenbasis.
private def Ustar1 : Matrix (Fin 2) (Fin 1) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (Fin.castLE hle)

-- The second coordinate frame, witnessing a strict trace inequality.
private def U2 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

private theorem hX_centered : Xmat * Matrix.centering (Fin 3) = Xmat := by
  ext i j
  rw [Matrix.mul_centering_apply]
  fin_cases i <;>
    simp [Xmat, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.of_apply,
      Fintype.card_fin];
    norm_num

private theorem hQ_eq : featureMatrix Xmat 1 = Xmat * Xmatᵀ := by
  simp only [featureMatrix, Matrix.mul_one, hX_centered]

private theorem hQ_diag : Xmat * Xmatᵀ = diagonal evals := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xmat, evals, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.of_apply] <;>
    norm_num

private theorem horder : Antitone evals := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact le_refl _
  · change (2 : ℝ) ≤ 6; norm_num
  · exact absurd hab (by decide)
  · exact le_refl _

private theorem hV : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp

private theorem heigen : featureMatrix Xmat 1 * 1 = 1 * diagonal evals := by
  rw [hQ_eq, hQ_diag, Matrix.mul_one, Matrix.one_mul]

private theorem hsum : ∑ j : Fin 1, evals (j.castLE hle) = 6 := by
  rw [Fin.sum_univ_one, show ((0 : Fin 1).castLE hle) = 0 from by decide]
  rfl

private theorem hmax :
    let Q := featureMatrix Xmat 1
    let Ustar := (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (Fin.castLE hle)
    Q.IsSymm ∧
    (∀ U : Matrix (Fin 2) (Fin 1) ℝ, Uᵀ * U = 1 →
      hsic (linearKernel Xmat U) 1 = (Uᵀ * Q * U).trace / (((3 : ℕ) : ℝ) - 1) ^ 2) ∧
    (∀ U : Matrix (Fin 2) (Fin 1) ℝ, Uᵀ * U = 1 →
      (Uᵀ * Q * U).trace ≤ ∑ j : Fin 1, evals (j.castLE hle)) ∧
    (Ustarᵀ * Ustar = 1 ∧
      (Ustarᵀ * Q * Ustar).trace = ∑ j : Fin 1, evals (j.castLE hle)) ∧
    (∀ (_hd₀ : 0 < 1) (hdp : 1 < 2),
      evals ⟨1, hdp⟩ < evals ⟨1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le 1 1) hdp⟩ →
      ∀ U : Matrix (Fin 2) (Fin 1) ℝ, Uᵀ * U = 1 →
        (Uᵀ * Q * U).trace = (∑ j : Fin 1, evals (j.castLE hle)) →
        ∃ R : orthogonalGroup (Fin 1) ℝ, U = Ustar * R.val) ∧
    ((1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef →
      Q.PosSemidef ∧ ∀ j : Fin 2, 0 ≤ evals j) :=
  hsic_maximization 3 2 1 hn3 hle Xmat 1 Matrix.isSymm_one evals 1 horder hV heigen

/-- Every orthonormal 1-frame scores at most the top eigenvalue 6. -/
theorem trace_le_six (U : Matrix (Fin 2) (Fin 1) ℝ) (hU : Uᵀ * U = 1) :
    (Uᵀ * featureMatrix Xmat 1 * U).trace ≤ 6 := by
  have h := hmax.2.2.1 U hU
  rwa [hsum] at h

/-- The leading 1-frame is orthonormal and attains the trace bound 6. -/
theorem leading_frame_optimal :
    Ustar1ᵀ * Ustar1 = 1 ∧ (Ustar1ᵀ * featureMatrix Xmat 1 * Ustar1).trace = 6 := by
  obtain ⟨horth, hopt⟩ := hmax.2.2.2.1
  rw [hsum] at hopt
  exact ⟨horth, hopt⟩

/-- The projected HSIC value at the leading frame is `6 / (3 - 1)² = 3 / 2`. -/
theorem hsic_value : hsic (linearKernel Xmat Ustar1) 1 = 3 / 2 := by
  have hopt := leading_frame_optimal.2
  have h := hmax.2.1 Ustar1 leading_frame_optimal.1
  rw [hopt] at h
  norm_num at h
  exact h

/-- Every 1-frame attaining trace 6 is a right orthogonal rotation of the leader. -/
theorem optimizer_unique (U : Matrix (Fin 2) (Fin 1) ℝ) (hU : Uᵀ * U = 1)
    (hopt : (Uᵀ * featureMatrix Xmat 1 * U).trace = 6) :
    ∃ R : orthogonalGroup (Fin 1) ℝ, U = Ustar1 * R.val := by
  have hgap : evals ⟨1, by norm_num⟩ <
      evals ⟨1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le 1 1) (by norm_num)⟩ := by
    change evals 1 < evals 0
    simp [evals]
    norm_num
  have hopt' : (Uᵀ * featureMatrix Xmat 1 * U).trace = ∑ j : Fin 1, evals (j.castLE hle) := by
    rw [hsum]
    exact hopt
  exact hmax.2.2.2.2.1 (by norm_num) (by norm_num) hgap U hU hopt'

/-- Identity supervision gives a positive semidefinite feature matrix. -/
theorem feature_psd : (featureMatrix Xmat 1).PosSemidef ∧ ∀ j : Fin 2, 0 ≤ evals j :=
  hmax.2.2.2.2.2 Matrix.PosSemidef.one

/-- The feature matrix has nonnegative trace. -/
theorem feature_trace_nonneg : 0 ≤ (featureMatrix Xmat 1).trace :=
  feature_psd.1.trace_nonneg

/-- The feature matrix is symmetric: off-diagonal entries agree. -/
theorem feature_symmetric_entries :
    (featureMatrix Xmat 1) 0 1 = (featureMatrix Xmat 1) 1 0 := by
  have h : (featureMatrix Xmat 1)ᵀ = featureMatrix Xmat 1 := hmax.1
  have h01 := congrFun (congrFun h 0) 1
  simpa [Matrix.transpose_apply] using h01.symm

/-- The second coordinate frame scores 2, strictly below the bound 6. -/
theorem second_frame_suboptimal :
    (U2ᵀ * U2 = 1) ∧ ((U2ᵀ * featureMatrix Xmat 1 * U2).trace = 2) := by
  constructor
  · ext i j
    fin_cases i; fin_cases j;
      simp [U2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  · rw [hQ_eq, hQ_diag]
    simp only [Matrix.trace_fin_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, U2, evals, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply]
    norm_num

end DomainsTest.Biology.SupervisedPCA
