/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds

/-!
# Tests for the row-sum and weighted quadratic-form bounds on the spectral radius

The matrix `[[1, 2], [3, 0]]`, whose row sums are both `3`, has spectral radius `3`; its diagonal
entry `1` is at most that. The matrix `A = [[1, 2], [1, 0]]`, positively symmetrizable as
`diag(1, 2) A` is symmetric, has real eigenvalues. The matrix
`diag(1, 0) + u uᵀ = [[2, 1], [1, 1]]`, with `u = (1, 1)` and weights `(1, 1)`, has spectral radius
at most `1 + 2 = 3`.
-/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.SpectralRadiusBounds

/-- A nonnegative matrix whose row sums are both `3`. -/
def K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 0]

theorem K_nonneg : ∀ i j, 0 ≤ K i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [K]

/-- The matrix `[[1, 2], [3, 0]]`, whose row sums are both `3`, has spectral radius `3`. -/
example : spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) = ENNReal.ofReal 3 := by
  have hrow : (fun i => ∑ j, K i j) = fun _ => 3 := by
    funext i
    fin_cases i <;> norm_num [K, Fin.sum_univ_two]
  have hlo := ofReal_inf'_rowSum_le_spectralRadius K_nonneg
  have hhi := spectralRadius_le_ofReal_sup'_rowSum K_nonneg
  rw [hrow, Finset.inf'_const] at hlo
  rw [hrow, Finset.sup'_const] at hhi
  exact le_antisymm hhi hlo

/-- The diagonal entry `1` of `[[1, 2], [3, 0]]` is at most its spectral radius. -/
example : ENNReal.ofReal 1 ≤ spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) := by
  simpa [K] using ofReal_diag_le_spectralRadius_of_nonneg K_nonneg 0

/-- The matrix `[[1, 2], [1, 0]]` is positively symmetrizable, with the weights `(1, 2)`, so its
complex eigenvalues are real. -/
example {z : ℂ} (hz : z ∈ spectrum ℂ ((!![1, 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
    (algebraMap ℝ ℂ))) : z.im = 0 := by
  have hA : (!![1, 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsPosSymmetrizable := by
    refine isPosSymmetrizable_iff.2 ⟨![1, 2], fun i => ?_, IsSymm.ext fun i j => ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> norm_num [diagonal_mul]
  exact hA.im_eq_zero_of_mem_spectrum hz

/-- The matrix `diag(1, 0) + u uᵀ = [[2, 1], [1, 1]]`, with `u = (1, 1)`, weights `(1, 1)`,
`c = 1` and `D = 1`, has spectral radius at most `1 + 2 = 3`. -/
example : spectralRadius ℂ ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ≤
    ENNReal.ofReal 3 := by
  have h := spectralRadius_diagonal_add_smul_vecMulVec_le (d := ![1, 0]) (u := ![1, 1])
    (w := ![1, 1]) (c := 1) (D := 1) (fun i => by fin_cases i <;> norm_num) zero_le_one
    (fun i => by fin_cases i <;> norm_num)
  have hM : (diagonal ![1, 0] + (1 : ℝ) • vecMulVec ![1, 1] fun i => ![(1 : ℝ), 1] i * ![1, 1] i) =
      !![2, 1; 1, 1] := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hM] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Fin.sum_univ_two]

end MathlibExtTest.LinearAlgebra.Matrix.SpectralRadiusBounds
