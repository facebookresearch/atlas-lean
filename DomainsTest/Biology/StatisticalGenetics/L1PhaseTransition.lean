/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.L1PhaseTransition.Noisy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distinguishing fixtures for sparse recovery and the normalized Lasso -/

open Matrix
open Domains.Biology.StatisticalGenetics.L1PhaseTransition

-- The sampling denominator is the marker count but the phase sparsity denominator is `n`.
example : undersampling 4 10 = 2 / 5 ∧ relativeSparsity 1 4 = 1 / 4 ∧
    relativeSparsity 1 4 * undersampling 4 10 = 1 / 10 := by
  norm_num [undersampling, relativeSparsity]

-- Zero coordinates contribute an absolute directional cost, even for a negative direction.
example : absSlope 3 (-2) = -2 ∧ absSlope (-3) (-2) = 2 ∧ absSlope 0 (-2) = 2 ∧
    l1Slope (![1, -1, 0] : Fin 3 → ℝ) ![-1, -1, 1] = 1 ∧
    l1Slope (![1, 1, 0] : Fin 3 → ℝ) ![-1, -1, 1] = -1 := by
  norm_num [absSlope, signOf, l1Slope, Fin.sum_univ_three]

private def signDesign : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 0, 1], ![0, 1, 1]]

-- One matrix measures both sign patterns on the same support, but only the mixed signs recover.
example : Recovers signDesign ![1, -1, 0] ∧ ¬ Recovers signDesign ![1, 1, 0] := by
  constructor
  · intro z hz hl
    have h₀ := congrFun hz (0 : Fin 2)
    have h₁ := congrFun hz (1 : Fin 2)
    norm_num [signDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h₀ h₁
    norm_num [Fin.sum_univ_three] at hl
    have h2 : z 2 = 0 := abs_eq_zero.mp (le_antisymm
      (by linarith [le_abs_self (z 0), neg_abs_le (z 1)]) (abs_nonneg _))
    have ha : z 0 = 1 := by linarith
    have hb : z 1 = -1 := by linarith
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact h2
  · intro h
    have he := h ![0, 0, 1] (by
      funext i
      fin_cases i <;> norm_num [signDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [Fin.sum_univ_three])
    have h₀ := congrFun he (0 : Fin 3)
    norm_num at h₀

private def duplicates : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 1

-- A nonzero null direction with zero slope violates the strict recovery criterion.
example : ¬ Recovers duplicates ![1, 0] := by
  intro hr
  let h : Fin 2 → ℝ := ![-1, 1]
  have hnull : duplicates *ᵥ h = 0 := by
    funext i
    norm_num [h, duplicates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : h ≠ 0 := by
    intro he
    have h₀ := congrFun he (0 : Fin 2)
    norm_num [h] at h₀
  have hs : l1Slope ![1, 0] h = 0 := by
    norm_num [h, l1Slope, absSlope, signOf, Fin.sum_univ_two]
  have hpos := (recovers_iff_slope_pos duplicates ![1, 0]).mp hr h hnull hne
  exact (ne_of_gt hpos) hs

-- Basis pursuit at zero data still picks the zero signal uniquely in this rank-deficient design.
example : Recovers duplicates 0 := recovers_zero duplicates

-- The closed score interval on zero coordinates admits ties in the fitted coefficients.
example : IsLassoMinimizer duplicates ![3] 1 ![2, 0] ∧
    IsLassoMinimizer duplicates ![3] 1 ![0, 2] := by
  constructor
  · apply (isLassoMinimizer_iff_kkt _ _ _ _ (by norm_num)).2
    intro j
    fin_cases j <;> norm_num [duplicates, residualScore, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, signOf]
  · apply (isLassoMinimizer_iff_kkt _ _ _ _ (by norm_num)).2
    intro j
    fin_cases j <;> norm_num [duplicates, residualScore, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, signOf]

-- The active coefficient with negative sign has residual score -λ, not +λ.
example : IsLassoMinimizer (fun (_ _ : Fin 1) => 1) ![-3] 1 ![-2] := by
  apply (isLassoMinimizer_iff_kkt _ _ _ _ (by norm_num)).2
  intro j
  fin_cases j
  norm_num [residualScore, Matrix.mulVec, Matrix.transpose, dotProduct, signOf]

-- The penalty rescales quadratically with the design and response, not linearly.
example : loss (2 • duplicates) (![6] : Fin 1 → ℝ) 4 ![2, 0] = 10 := by
  norm_num [loss, duplicates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- A constant log ratio here would lose the distinct marker, sample, and sparsity factors.
example : noisyFactor 4 8 2 (3 / 2) 1 = 3 * (Real.log 2) ^ 2 := by
  have h₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h₈ : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  unfold noisyFactor
  push_cast
  rw [h₄, h₈]
  have he : (1 + (1 : ℝ)) * 2 * (3 / 2) * (3 * Real.log 2) * (2 * Real.log 2) *
      Real.log 2 ^ 2 / 4 = (3 * Real.log 2 ^ 2) ^ 2 := by ring
  rw [he, Real.sqrt_sq (by positivity)]

-- The diagnostic is a ratio of norms, not the squared relative error.
example : relativeError (![4, 0] : Fin 2 → ℝ) ![2, 0] = 1 / 2 := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [relativeError, Fin.sum_univ_two, h16, h4]

-- The half-normal factor is needed at zero threshold for a nondense signal.
example : coneTrial (1 / 4) 0 = 1 := coneTrial_zero _

-- A dense signal uses the full active-coordinate cost and needs the full dimension.
example : coneTrial 1 2 = 5 ∧ coneThreshold 1 = 1 := by
  exact ⟨by norm_num [coneTrial], coneThreshold_dense⟩

-- Zero noise sets the prescribed Lasso penalty to zero, not to basis pursuit.
example : IsLassoMinimizer duplicates ![0] (tuning 1 2 0) ![1, -1] := by
  have h : tuning 1 2 0 = 0 := by simp [tuning]
  rw [h, isLassoMinimizer_iff_kkt _ _ _ _ le_rfl]
  intro j
  fin_cases j <;> norm_num [duplicates, residualScore, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
