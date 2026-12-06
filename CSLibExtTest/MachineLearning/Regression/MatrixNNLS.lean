/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.MatrixNNLS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rectangular, coupled and rank-deficient examples of shared-design NNLS -/

namespace Cslib.MachineLearning.LeastSquares.MatrixNNLSTests

open Matrix
open scoped Matrix.Norms.Frobenius

-- Three columns for two coefficients. The middle column couples the two coefficients.
private noncomputable def F : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1/2, 1; 0, 1/2, 0]
private noncomputable def M : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0]
private noncomputable def U : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 2]
private noncomputable def clip : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i t => max 0 (U i t)
private noncomputable def best : Matrix (Fin 2) (Fin 2) ℝ := !![8/9, 0; 0, 2]

example : (∀ t j, 0 ≤ F t j) ∧ (∀ j, ∑ t, F t j = 1) ∧ (∀ i j, 0 ≤ M i j) := by
  refine ⟨fun t j => ?_, fun j => ?_, fun i j => ?_⟩
  · fin_cases t <;> fin_cases j <;> norm_num [F]
  · fin_cases j <;> norm_num [F, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> norm_num [M]

-- The unrestricted coefficient matrix solves the rectangular system exactly.
example : U * F = M ∧ U 0 1 < 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, F, U, M, Fin.sum_univ_two]
  · norm_num [U]

private theorem design_injective : Function.Injective Fᵀ.mulVec := by
  intro u v huv
  have h₀ := congrFun huv (0 : Fin 3)
  have h₁ := congrFun huv (1 : Fin 3)
  norm_num [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
  funext t
  fin_cases t <;> linarith

example : ∃! H, IsMatrixNNLS F M H := existsUnique_isMatrixNNLS_of_injective F M design_injective

private theorem rss_first (v : Fin 2 → ℝ) :
    rss Fᵀ (M 0) v = 2 * (v 0 - 1) ^ 2 + ((v 0 + v 1) / 2) ^ 2 := by
  norm_num [rss_eq_sum, F, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ring

private theorem rss_second (v : Fin 2 → ℝ) :
    rss Fᵀ (M 1) v = 2 * (v 0) ^ 2 + (1 - (v 0 + v 1) / 2) ^ 2 := by
  norm_num [rss_eq_sum, F, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ring

-- The two rows really can move independently: one hits the boundary, the other fits exactly.
private theorem best_fit : IsMatrixNNLS F M best := by
  apply (isMatrixNNLS_iff_rows _ _ _).2
  intro i
  refine ⟨fun t => ?_, isMinOn_iff.mpr fun v hv => ?_⟩
  · fin_cases i <;> fin_cases t <;> norm_num [best]
  · fin_cases i
    · rw [rss_first, rss_first]
      have hx : 0 ≤ v 0 := hv 0
      have hy : 0 ≤ v 1 := hv 1
      norm_num [best]
      nlinarith [sq_nonneg (v 0 - 8/9), mul_nonneg hx hy, sq_nonneg (v 1)]
    · rw [rss_second, rss_second]
      norm_num [best] <;> positivity

private theorem best_error : ‖best * F - M‖ ^ 2 = 2 / 9 := by
  rw [frobenius_residual_sq_eq_sum_rss, Fin.sum_univ_two, rss_first, rss_second]
  norm_num [best]

-- Clipping the negative coefficient leaves a feasible matrix, but keeping its first
-- coefficient equal to one is suboptimal. The constrained minimum is strictly positive.
example : (∀ i, 0 ≤ clip i) ∧ ‖clip * F - M‖ ^ 2 = 1 / 4 ∧
    ¬ IsMatrixNNLS F M clip := by
  have hc : ‖clip * F - M‖ ^ 2 = 1 / 4 := by
    rw [frobenius_residual_sq_eq_sum_rss, Fin.sum_univ_two, rss_first, rss_second]
    norm_num [clip, U]
  refine ⟨fun i t => le_max_left _ _, hc, fun h => ?_⟩
  have hle := isMinOn_iff.mp h.2 best best_fit.1
  change ‖clip * F - M‖ ^ 2 ≤ ‖best * F - M‖ ^ 2 at hle
  rw [hc, best_error] at hle
  norm_num at hle

example : ¬ ∃ G : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, 0 ≤ G i) ∧ G * F = M := by
  apply best_fit.residual_pos_iff.mp
  rw [best_error]
  norm_num

-- This design has three identical normalized columns and two identical coefficient directions.
private noncomputable def flat : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun _ _ => 1 / 2
private noncomputable def ones : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ => 1
private noncomputable def splitRow (a : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ => ![a, 2 - a]

example : (∀ t j, 0 ≤ flat t j) ∧ (∀ j, ∑ t, flat t j = 1) := by
  constructor
  · intro t j; norm_num [flat]
  · intro j; norm_num [flat, Fin.sum_univ_two]

private theorem split_fit (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    IsMatrixNNLS flat ones (splitRow a) := by
  apply isMatrixNNLS_of_exact
  · intro i t
    fin_cases t
    · exact ha
    · exact sub_nonneg.mpr ha'
  · ext i j
    simp [Matrix.mul_apply, splitRow, flat, ones, Fin.sum_univ_two] <;> ring

example : splitRow 0 ≠ splitRow 2 ∧ IsMatrixNNLS flat ones (splitRow 0) ∧
    IsMatrixNNLS flat ones (splitRow 2) := by
  refine ⟨fun he => ?_, split_fit 0 (by norm_num) (by norm_num), split_fit 2 (by norm_num) le_rfl⟩
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 2) ℝ => A 0 0) he
  norm_num [splitRow] at h

-- Same deficient design, different response: its only nonnegative exact fit to zero is zero.
example : ∃! H : Matrix (Fin 1) (Fin 2) ℝ, IsMatrixNNLS flat 0 H := by
  have hn : ∀ i : Fin 1, 0 ≤ (0 : Matrix (Fin 1) (Fin 2) ℝ) i := fun _ _ => le_rfl
  refine ⟨0, isMatrixNNLS_of_exact hn (Matrix.zero_mul _), fun H hH => ?_⟩
  have hfit : H * flat = 0 := by
    by_contra h
    have hp : 0 < ‖H * flat - 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
    exact (hH.residual_pos_iff.mp hp) ⟨0, hn, Matrix.zero_mul _⟩
  funext i t
  have he := congrArg (fun A : Matrix (Fin 1) (Fin 3) ℝ => A i 0) hfit
  norm_num [Matrix.mul_apply, flat, Fin.sum_univ_two] at he
  have h₀ : 0 ≤ H i 0 := hH.1 i 0
  have h₁ : 0 ≤ H i 1 := hH.1 i 1
  fin_cases t <;> change _ = (0 : ℝ) <;> linarith

end Cslib.MachineLearning.LeastSquares.MatrixNNLSTests
