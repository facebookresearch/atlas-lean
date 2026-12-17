/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.MatrixExponentialApproximateEigenpairs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for matrix exponential error from approximate eigenpairs

The examples use a negative diagonal generator and a scaled invertible basis with nonzero
residual and Gram defect. They cover positive time with positive and zero `lambdaPlus`, initial
values, Gram norms, conditioning, largest eigenvalues, a nonidentity orthogonal basis, a
nonorthogonal basis, and a Gram defect outside the conditioning hypothesis.

The private fixtures and their verification lemmas are:

* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.S`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.V`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hS`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hV`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hInv`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hGram`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hNorms`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hPlus`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hZero`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.Q`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hQ`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hQunit`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.W`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hW`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hWInv`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hWGram`.
* `MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs.hWNorms`.

## Main results

The examples derive concrete consequences of
[`MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.matrix_exp_approximate_eigenpairs`](https://github.com/facebookresearch/atlas-lean).

Sources: C. Moler and C. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a
Matrix, Twenty-Five Years Later*, SIAM Review 45 (2003), 3–49, Section 2 and Method 14
(similarity and eigenvector conditioning). G. H. Golub and
C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press (2013),
Theorem 2.4.1 (real singular value decomposition).
-/

namespace MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs

open scoped Matrix.Norms.L2Operator
open _root_.Matrix
open MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted

private def S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, -2]

private noncomputable def V : Matrix (Fin 2) (Fin 2) ℝ := (6 / 5 : ℝ) • 1

private theorem hS : (-S).PosSemidef := by
  rw [S, diagonal_neg, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem hV : IsUnit V := by
  apply (isUnit_iff_isUnit_det V).mpr
  norm_num [V, Matrix.det_fin_two]

private theorem hInv : V⁻¹ = (5 / 6 : ℝ) • 1 := by
  apply Matrix.inv_eq_right_inv
  norm_num [V, smul_mul_smul_comm, smul_smul]

private theorem hGram : Vᵀ * V - 1 = (11 / 25 : ℝ) • 1 := by
  simp only [V, transpose_smul, transpose_one, smul_mul_smul_comm, mul_one]
  calc
    _ = ((6 / 5 : ℝ) * (6 / 5) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sub_smul, one_smul]
    _ = _ := by norm_num

private theorem hNorms : ‖V‖ = 6 / 5 ∧ ‖V⁻¹‖ = 5 / 6 ∧ ‖Vᵀ * V - 1‖ = 11 / 25 := by
  rw [hInv, hGram, V]
  norm_num [norm_smul]

private theorem hPlus : max 0 (Finset.univ.sup' Finset.univ_nonempty ![(1 : ℝ), 0]) = 1 := by
  norm_num [Fin.univ_succ, Finset.sup'_insert, Finset.sup'_singleton]

private theorem hZero : max 0 (Finset.univ.sup' Finset.univ_nonempty ![(-1 : ℝ), -3]) = 0 := by
  norm_num [Fin.univ_succ, Finset.sup'_insert, Finset.sup'_singleton]

example : S * V - V * diagonal ![(1 : ℝ), 0] ≠ 0 := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  norm_num [S, V, Matrix.mul_apply, Fin.sum_univ_two] at h00

example : S * V - V * diagonal ![(-1 : ℝ), -3] ≠ 0 := by
  intro h
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) h
  norm_num [S, V, Matrix.mul_apply, Fin.sum_univ_two] at h11

example :
    ‖NormedSpace.exp S - V * NormedSpace.exp (diagonal ![(1 : ℝ), 0]) * V⁻¹‖ ≤
      ‖S * V - V * diagonal ![(1 : ℝ), 0]‖ * (5 / 6) * Real.exp 1 ∧
    ‖NormedSpace.exp S - V * NormedSpace.exp (diagonal ![(1 : ℝ), 0]) * Vᵀ‖ ≤
      (‖S * V - V * diagonal ![(1 : ℝ), 0]‖ * (5 / 6) + 11 / 25) * Real.exp 1 := by
  have h := (matrix_exp_approximate_eigenpairs S V ![(1 : ℝ), 0] hS hV).1 1 zero_le_one
  norm_num only [Matrix.l2_opNorm_toEuclideanCLM, one_smul, one_mul, hPlus,
    hNorms.1, hNorms.2.1, hNorms.2.2] at h
  simpa only [mul_one] using h

example :
    ‖NormedSpace.exp S - V * NormedSpace.exp (diagonal ![(-1 : ℝ), -3]) * V⁻¹‖ ≤
      ‖S * V - V * diagonal ![(-1 : ℝ), -3]‖ * (5 / 6) ∧
    ‖NormedSpace.exp S - V * NormedSpace.exp (diagonal ![(-1 : ℝ), -3]) * Vᵀ‖ ≤
      ‖S * V - V * diagonal ![(-1 : ℝ), -3]‖ * (5 / 6) + 11 / 25 := by
  have h := (matrix_exp_approximate_eigenpairs S V ![(-1 : ℝ), -3] hS hV).1 1 zero_le_one
  norm_num only [Matrix.l2_opNorm_toEuclideanCLM, one_smul, one_mul, hZero,
    hNorms.1, hNorms.2.1, hNorms.2.2, Real.exp_zero, mul_one] at h
  exact h

example : ‖1 - V * Vᵀ‖ = 11 / 25 := by
  have h := (matrix_exp_approximate_eigenpairs S V ![(1 : ℝ), 0] hS hV).2.2.2.1
  simpa only [Matrix.l2_opNorm_toEuclideanCLM, hNorms.2.2] using h

example : ¬ (∀ t : ℝ, 0 ≤ t → V * NormedSpace.exp (t • diagonal ![(1 : ℝ), 0]) * Vᵀ =
    NormedSpace.exp (t • (V * diagonal ![(1 : ℝ), 0] * Vᵀ))) := by
  intro h
  have hO := (matrix_exp_approximate_eigenpairs S V ![(1 : ℝ), 0] hS hV).2.2.2.2.1.mp h
  have hG := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hO
  have hz : ‖Vᵀ * V - 1‖ = 0 := by rw [hG, sub_self, norm_zero]
  rw [hNorms.2.2] at hz
  norm_num at hz

example : ‖V‖ ≤ Real.sqrt (36 / 25) ∧ ‖V⁻¹‖ ≤ (Real.sqrt (14 / 25))⁻¹ ∧
    ‖V‖ * ‖V⁻¹‖ ≤ Real.sqrt (18 / 7) := by
  have h := (matrix_exp_approximate_eigenpairs S V ![(1 : ℝ), 0] hS hV).2.2.2.2.2.2
    (by simpa only [Matrix.l2_opNorm_toEuclideanCLM, hNorms.2.2] using
      (show (11 : ℝ) / 25 < 1 by norm_num))
  have ha := h.1
  have hb := h.2.1
  have hc := h.2.2.1
  norm_num only [Matrix.l2_opNorm_toEuclideanCLM, hNorms.2.2] at ha hb hc
  exact ⟨ha, hb, hc⟩

example (hG : (V * diagonal ![(1 : ℝ), 0] * Vᵀ).IsHermitian) : hG.lambdaMax ≤ 36 / 25 := by
  have h := (matrix_exp_approximate_eigenpairs S V ![(1 : ℝ), 0] hS hV).2.2.2.2.2.2
    (by simpa only [Matrix.l2_opNorm_toEuclideanCLM, hNorms.2.2] using
      (show (11 : ℝ) / 25 < 1 by norm_num))
  have hg := h.2.2.2
  norm_num only [Matrix.l2_opNorm_toEuclideanCLM, hNorms.2.2, hPlus] at hg
  exact hg

private def Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private theorem hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]

private theorem hQunit : IsUnit Q :=
  (Matrix.isUnit_iff_isUnit_det Q).mpr
    (Matrix.isUnit_det_of_right_inverse ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ))

example : Q ≠ 1 := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  norm_num [Q] at h00

example : ∀ t : ℝ, 0 ≤ t → Q * NormedSpace.exp (t • diagonal ![(1 : ℝ), 0]) * Qᵀ =
    NormedSpace.exp (t • (Q * diagonal ![(1 : ℝ), 0] * Qᵀ)) :=
  (matrix_exp_approximate_eigenpairs S Q ![(1 : ℝ), 0] hS hQunit).2.2.2.2.1.mpr hQ

example : V * NormedSpace.exp ((0 : ℝ) • diagonal ![(1 : ℝ), 0]) * V⁻¹ = 1 ∧
    V * NormedSpace.exp ((0 : ℝ) • diagonal ![(1 : ℝ), 0]) * Vᵀ = (36 / 25 : ℝ) • 1 := by
  have h := matrix_exp_approximate_eigenpairs S V ![(1 : ℝ), 0] hS hV
  refine ⟨h.2.1, ?_⟩
  calc
    _ = V * Vᵀ := h.2.2.1
    _ = _ := by norm_num [V, transpose_smul, smul_mul_smul_comm, smul_smul]

private noncomputable def W : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

private theorem hW : IsUnit W := by
  apply (isUnit_iff_isUnit_det W).mpr
  norm_num [W, Matrix.det_fin_two]

private theorem hWInv : W⁻¹ = (1 / 2 : ℝ) • 1 := by
  apply Matrix.inv_eq_right_inv
  norm_num [W, smul_mul_smul_comm, smul_smul]

private theorem hWGram : Wᵀ * W - 1 = (3 : ℝ) • 1 := by
  simp only [W, transpose_smul, transpose_one, smul_mul_smul_comm, mul_one]
  calc
    _ = ((2 : ℝ) * 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sub_smul, one_smul]
    _ = _ := by norm_num

private theorem hWNorms : ‖W‖ = 2 ∧ ‖W⁻¹‖ = 1 / 2 ∧ ‖Wᵀ * W - 1‖ = 3 := by
  rw [hWInv, hWGram, W]
  norm_num [norm_smul]

example : ¬ ‖Wᵀ * W - 1‖ < 1 ∧
    ‖NormedSpace.exp S - W * NormedSpace.exp (diagonal ![(1 : ℝ), 0]) * Wᵀ‖ ≤
      (‖S * W - W * diagonal ![(1 : ℝ), 0]‖ * (1 / 2) + 3) * Real.exp 1 := by
  constructor
  · rw [hWNorms.2.2]
    norm_num
  · have h := (matrix_exp_approximate_eigenpairs S W ![(1 : ℝ), 0] hS hW).1 1 zero_le_one
    simp only [Matrix.l2_opNorm_toEuclideanCLM, one_smul, one_mul, hPlus,
      hWNorms.1, hWNorms.2.1, hWNorms.2.2] at h
    norm_num at h
    exact h.2

example (hG : (W * diagonal ![(1 : ℝ), 0] * Wᵀ).IsHermitian) : hG.lambdaMax ≤ 4 := by
  have h := (matrix_exp_approximate_eigenpairs S W ![(1 : ℝ), 0] hS hW).2.2.2.2.2.1
  norm_num only [Matrix.l2_opNorm_toEuclideanCLM, hWNorms.1, hPlus] at h
  exact h

end MathlibExtTest.Analysis.Matrix.MatrixExponentialApproximateEigenpairs
