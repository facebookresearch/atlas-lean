/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.OaxacaBlinderCalibration
public import Mathlib.Tactic.NormNum

/-!
# Tests for linear calibration of generalized Oaxaca–Blinder estimators

* The residual sum of squares of the rows and responses of a set of units sums over the set.
* Calibrated and singly calibrated predictions evaluate as affine functions of the predictions.
* With two units, unit `0` treated and exact predictions of the treated outcome, the coefficients
  `(0, 0, 1)` are a calibration fit of the treated arm and the zero coefficients are not.
* Calibration fits exist, and their predictions are unbiased on each arm.
* The zero logistic coefficients give propensity `1/2`, and with constant propensity `1/2` the
  inverse probability weighted estimator of outcomes `4` (treated) and `2` (control) is the
  difference in means `2`.
-/

@[expose] public section

namespace Cslib.MachineLearning.OaxacaBlinderCalibrationTests

open Cslib.MachineLearning.OaxacaBlinderCalibration
open Cslib.MachineLearning.LeastSquares (rss)
open MathlibExt.Probability.Causality MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
open Matrix

/-- One covariate per unit, `x₀ = 2` and `x₁ = 5`. -/
def x2 : Fin 2 → Fin 1 → ℝ := ![![2], ![5]]

/-- Both prediction functions read the covariate. -/
def μid : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ v => v 0

/-- Potential outcomes equal to the covariate. -/
def y2 : Fin 2 → Fin 2 → ℝ := fun _ i => x2 i 0

/-- Unit `0` is treated. -/
def S0 : Finset (Fin 2) := {0}

/-! ### Least squares over a set of units -/

/-- One feature, equal to `1` for both units. -/
def X1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1

/-- Responses `3, 7`: over `S₀ = {0}` only the residual `3 - θ` of unit `0` counts. -/
example (θ : Fin 1 → ℝ) :
    rss (Matrix.of ((S0 : Set (Fin 2)).indicator fun i => X1 i))
      ((S0 : Set (Fin 2)).indicator ![3, 7]) θ = (3 - θ 0) ^ 2 := by
  rw [rss_indicator]
  simp [S0, X1, mulVec, dotProduct]

/-! ### Calibrated predictions -/

/-- `μ̂_OLS,1(v) = 1 + 2 μ̂₀(v) + 3 μ̂₁(v)` at `v = 2`. -/
example : calibratedPrediction μid (fun _ => ![1, 2, 3]) 1 ![2] = 11 := by
  norm_num [calibratedPrediction, μid]

/-- The singly calibrated prediction of arm `0` reads `μ̂₀` only. -/
example : singlyCalibratedPrediction (fun z v => if z = 0 then v 0 else 100)
    (fun _ => ![1, 2]) 0 ![2] = 5 := by
  norm_num [singlyCalibratedPrediction]

/-! ### Calibration fits -/

/-- Exact predictions of the treated outcome: the coefficients `(0, 0, 1)` reproduce it, so their
residual sum of squares over the treated arm is `0`, and they are a calibration fit. -/
theorem isCalibrationFit_exact : IsCalibrationFit y2 x2 μid S0 1 ![0, 0, 1] := by
  intro θ'
  rw [rss_indicator, rss_indicator]
  have h : ∑ i ∈ arm S0 1, (y2 1 i - (calibrationDesign x2 μid *ᵥ ![0, 0, 1]) i) ^ 2 = 0 := by
    simp [arm, S0, y2, x2, μid, calibrationDesign, mulVec, dotProduct, Fin.sum_univ_three]
  rw [h]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The zero coefficients leave the residual `2` on the treated unit, so they are not a
calibration fit. -/
example : ¬ IsCalibrationFit y2 x2 μid S0 1 0 := by
  intro h
  have := h ![0, 0, 1]
  rw [rss_indicator, rss_indicator] at this
  simp [arm, S0, y2, x2, μid, calibrationDesign, mulVec, dotProduct, Fin.sum_univ_three] at this

/-- Calibration fits and single calibration fits exist for every assignment and arm. -/
example (S : Finset (Fin 2)) (z : Fin 2) :
    (∃ θ, IsCalibrationFit y2 x2 μid S z θ) ∧ ∃ θ, IsSingleCalibrationFit y2 x2 μid S z θ :=
  ⟨exists_isCalibrationFit _ _ _ _ _, exists_isSingleCalibrationFit _ _ _ _ _⟩

/-- Calibrated predictions are unbiased on each arm. -/
example (S : Finset (Fin 2)) (θ : Fin 2 → Fin 3 → ℝ)
    (hθ : ∀ z, IsCalibrationFit y2 x2 μid S z (θ z)) (z : Fin 2) :
    ∑ i ∈ arm S z, calibratedPrediction μid θ z (x2 i) = ∑ i ∈ arm S z, y2 z i :=
  sum_calibratedPrediction_eq y2 x2 μid S θ z (hθ z)

/-! ### Propensities and inverse probability weighting -/

/-- The zero logistic coefficients give propensity `σ(0) = 1/2`. -/
example (i : Fin 2) : fittedPropensity x2 μid 0 i = 1 / 2 := by
  simp [fittedPropensity, Real.sigmoid_zero]

/-- Treated outcome `4` on unit `0` and control outcome `2` on unit `1`. -/
def y42 : Fin 2 → Fin 2 → ℝ := fun z i => if z = 1 then (if i = 0 then 4 else 0)
  else (if i = 1 then 2 else 0)

/-- With the constant propensity `1/2 = n₁ / N`, inverse probability weighting gives
`(4 / (1/2) - 2 / (1/2)) / 2 = 2`, the difference in means. -/
example : ipwEstimator y42 (fun _ => ((1 : ℕ) : ℝ) / (2 : ℕ)) S0 = 2 ∧
    ipwEstimator y42 (fun _ => ((1 : ℕ) : ℝ) / (2 : ℕ)) S0 = diffInMeans (y42 0) (y42 1) S0 := by
  refine ⟨?_, ipwEstimator_const y42 S0 (by simp [S0]) (by norm_num) (by norm_num)⟩
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  simp only [ipwEstimator, S0, hc, Finset.sum_singleton, y42]
  norm_num

end Cslib.MachineLearning.OaxacaBlinderCalibrationTests
