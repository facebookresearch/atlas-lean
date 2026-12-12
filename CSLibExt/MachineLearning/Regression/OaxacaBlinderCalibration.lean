/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder

/-!
# Linear calibration of generalized Oaxaca–Blinder estimators

In a completely randomized experiment with `N` units, treated set `S` and fitted prediction
functions `μ̂₀`, `μ̂₁` of the potential outcomes, Cohen and Fogarty calibrate the predictions by
ordinary least squares within each arm: for `z = 0, 1`, regress the observed outcomes `yᵢ(z)` of
the units of arm `z` on an intercept and the pseudo-features `(μ̂₀(xᵢ), μ̂₁(xᵢ))`, and predict
with the fitted equation `μ̂_OLS,z = α̂_z + β̂_z,0 μ̂₀ + β̂_z,1 μ̂₁`. The linearly calibrated
estimator is the generalized Oaxaca–Blinder estimator of these predictions. The singly
calibrated estimator they compare it with regresses arm `z` on an intercept and `μ̂_z` only. The
inverse probability weighted estimator weights the observed outcomes by propensities fitted by
logistic regression of the treatment indicators on an intercept and the pseudo-features.

An arm-wise regression is written as a least-squares problem over all `N` units in which the
rows and responses of the units outside the arm are zero (`Set.indicator`), so that
`Cslib.MachineLearning.LeastSquares.rss` is the residual sum of squares over the arm
(`rss_indicator`). Fits are minimizers, which always exist for least squares
(`exists_isCalibrationFit`, `exists_isSingleCalibrationFit`) but need not be unique; a logistic
fit may not exist (for instance when the pseudo-features separate the arms).

## Main definitions

* `calibrationDesign`, `IsCalibrationFit`, `calibratedPrediction`: the pseudo-feature design,
  arm-wise least-squares calibration fits and the calibrated predictions `μ̂_OLS,z`.
* `singleCalibrationDesign`, `IsSingleCalibrationFit`, `singlyCalibratedPrediction`: the same
  with the single pseudo-feature `μ̂_z`.
* `IsPropensityFit`, `fittedPropensity`, `ipwEstimator`: logistic propensity fits, the fitted
  propensities and the inverse probability weighted estimator.

## Main results

* `rss_indicator`: the residual sum of squares of the rows and responses of a set of units is
  the sum of squared residuals over the set.
* `exists_isCalibrationFit`, `exists_isSingleCalibrationFit`: calibration fits exist.
* `sum_calibratedPrediction_eq`, `sum_singlyCalibratedPrediction_eq`: the intercepts make the
  calibrated predictions prediction unbiased, `∑_{i ∈ arm z} μ̂_OLS,z(xᵢ) = ∑_{i ∈ arm z} yᵢ(z)`.
* `ipwEstimator_const`: with the constant propensity `n₁ / N`, the inverse probability weighted
  estimator is the difference in means.

## References

* P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
  estimators", Biometrika (2024), https://doi.org/10.1093/biomet/asad036; read as
  arXiv:2012.09246v3, Sections 2–4 (equations (1) and (2)) and Proposition A.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.OaxacaBlinderCalibration

open Matrix Finset
open Cslib.MachineLearning.LeastSquares (rss rss_eq_sum exists_rss_le rss_le_iff_normal
  normal_iff)
open Cslib.MachineLearning.LogisticSVM (logisticNLL)
open MathlibExt.Probability.Causality MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder

variable {N k : ℕ}

/-- **Pseudo-feature design.** For covariates `x` and prediction functions `μ̂₀`, `μ̂₁`, the
matrix with row `(1, μ̂₀(xᵢ), μ̂₁(xᵢ))` for unit `i`: an intercept and the predicted potential
outcomes `x̃ᵢ = (μ̂₀(xᵢ), μ̂₁(xᵢ))`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3 (the pseudo-features `x̃ᵢ`, with the intercept of
equation (2)) and Section 4 (the logistic regression on an intercept and `x̃ᵢ`). -/
def calibrationDesign (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ) :
    Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun i => ![1, μ 0 (x i), μ 1 (x i)]

/-- **Linear calibration fit of an arm.** For potential outcomes `y`, covariates `x`, prediction
functions `μ̂₀`, `μ̂₁`, a treated set `S` and an arm `z`, `θ = (α, β₀, β₁)` minimizes
`∑_{i ∈ arm S z} (yᵢ(z) - α - β₀ μ̂₀(xᵢ) - β₁ μ̂₁(xᵢ))²` (`rss_indicator`): the least-squares
regression of the observed outcomes of arm `z` on an intercept and the pseudo-features, written
over all units with the rows and responses of the other arm set to zero.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3, equation (2). -/
def IsCalibrationFit (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) (z : Fin 2) (θ : Fin 3 → ℝ) : Prop :=
  ∀ θ', rss (Matrix.of ((arm S z : Set (Fin N)).indicator fun i => calibrationDesign x μ i))
      ((arm S z : Set (Fin N)).indicator (y z)) θ ≤
    rss (Matrix.of ((arm S z : Set (Fin N)).indicator fun i => calibrationDesign x μ i))
      ((arm S z : Set (Fin N)).indicator (y z)) θ'

/-- **Linearly calibrated predictions.** For prediction functions `μ̂₀`, `μ̂₁` and coefficients
`θ_z = (α̂_z, β̂_z,0, β̂_z,1)` for each arm `z`, the prediction
`μ̂_OLS,z(v) = α̂_z + β̂_z,0 μ̂₀(v) + β̂_z,1 μ̂₁(v)`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3, equation (2). -/
noncomputable def calibratedPrediction (μ : Fin 2 → (Fin k → ℝ) → ℝ) (θ : Fin 2 → Fin 3 → ℝ)
    (z : Fin 2) (v : Fin k → ℝ) : ℝ :=
  θ z 0 + θ z 1 * μ 0 v + θ z 2 * μ 1 v

/-- **Single pseudo-feature design of an arm.** For covariates `x`, prediction functions `μ̂₀`,
`μ̂₁` and an arm `z`, the matrix with row `(1, μ̂_z(xᵢ))` for unit `i`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3, describing the singly calibrated estimator of Guo and
Basse, in whose regression for arm `z` the prediction `μ̂_{1-z}` is not a predictor. -/
def singleCalibrationDesign (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ) (z : Fin 2) :
    Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i => ![1, μ z (x i)]

/-- **Single calibration fit of an arm.** For potential outcomes `y`, covariates `x`, prediction
functions `μ̂₀`, `μ̂₁`, a treated set `S` and an arm `z`, `θ = (a, b)` minimizes
`∑_{i ∈ arm S z} (yᵢ(z) - a - b μ̂_z(xᵢ))²` (`rss_indicator`): the least-squares regression of
the observed outcomes of arm `z` on an intercept and `μ̂_z` alone.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3, describing the singly calibrated estimator of Guo and
Basse. -/
def IsSingleCalibrationFit (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) (z : Fin 2) (θ : Fin 2 → ℝ) : Prop :=
  ∀ θ', rss (Matrix.of ((arm S z : Set (Fin N)).indicator fun i => singleCalibrationDesign x μ z i))
      ((arm S z : Set (Fin N)).indicator (y z)) θ ≤
    rss (Matrix.of ((arm S z : Set (Fin N)).indicator fun i => singleCalibrationDesign x μ z i))
      ((arm S z : Set (Fin N)).indicator (y z)) θ'

/-- **Singly calibrated predictions.** For prediction functions `μ̂₀`, `μ̂₁` and coefficients
`θ_z = (a_z, b_z)` for each arm `z`, the prediction `a_z + b_z μ̂_z(v)`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3, describing the singly calibrated estimator of Guo and
Basse. -/
noncomputable def singlyCalibratedPrediction (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (θ : Fin 2 → Fin 2 → ℝ) (z : Fin 2) (v : Fin k → ℝ) : ℝ :=
  θ z 0 + θ z 1 * μ z v

/-- **Logistic propensity fit.** For covariates `x`, prediction functions `μ̂₀`, `μ̂₁` and a
treated set `S`, `γ` minimizes the logistic negative log-likelihood `logisticNLL` of the
treatment indicators `Zᵢ` (`1` on `S`, `0` elsewhere) on an intercept and the pseudo-features
(`calibrationDesign`): a maximum likelihood fit of the logistic regression of `Zᵢ` on
`(1, μ̂₀(xᵢ), μ̂₁(xᵢ))`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 4. -/
def IsPropensityFit (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N))
    (γ : Fin 3 → ℝ) : Prop :=
  ∀ γ', logisticNLL (calibrationDesign x μ) ((S : Set (Fin N)).indicator 1) γ ≤
    logisticNLL (calibrationDesign x μ) ((S : Set (Fin N)).indicator 1) γ'

/-- **Fitted propensity.** For covariates `x`, prediction functions `μ̂₀`, `μ̂₁` and logistic
coefficients `γ`, the probability `π̂(x̃ᵢ) = σ(γ₀ + γ₁ μ̂₀(xᵢ) + γ₂ μ̂₁(xᵢ))` of unit `i`, with
`σ = Real.sigmoid`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 4. -/
noncomputable def fittedPropensity (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (γ : Fin 3 → ℝ) (i : Fin N) : ℝ :=
  Real.sigmoid ((calibrationDesign x μ *ᵥ γ) i)

/-- **Inverse probability weighted estimator.** For potential outcomes `y`, propensities `π` and
a treated set `S`, `N⁻¹ ∑_{i ∈ S} yᵢ(1) / πᵢ - N⁻¹ ∑_{i ∉ S} yᵢ(0) / (1 - πᵢ)`.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 4 (the estimator `τ̂_ipw`). -/
noncomputable def ipwEstimator (y : Fin 2 → Fin N → ℝ) (π : Fin N → ℝ) (S : Finset (Fin N)) :
    ℝ :=
  ((∑ i ∈ S, y 1 i / π i) - ∑ i ∈ Sᶜ, y 0 i / (1 - π i)) / N

/-- **Residual sum of squares over a set of units.** With the rows and responses of the units
outside `T` set to zero, the residual sum of squares is `∑_{i ∈ T} (yᵢ - (X θ)ᵢ)²`.

Source: derived here from `Cslib.MachineLearning.LeastSquares.rss_eq_sum`. -/
theorem rss_indicator {ι : Type*} [Fintype ι] (T : Finset (Fin N)) (X : Matrix (Fin N) ι ℝ)
    (y : Fin N → ℝ) (θ : ι → ℝ) :
    rss (Matrix.of ((T : Set (Fin N)).indicator fun i => X i)) ((T : Set (Fin N)).indicator y) θ =
      ∑ i ∈ T, (y i - (X *ᵥ θ) i) ^ 2 := by
  rw [rss_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  have h1 : ∀ i ∈ Finset.univ.filter (· ∈ T),
      ((T : Set (Fin N)).indicator y i -
        (Matrix.of ((T : Set (Fin N)).indicator fun i => X i) *ᵥ θ) i) ^ 2 =
        (y i - (X *ᵥ θ) i) ^ 2 := by
    intro i hi
    have hiT : i ∈ T := (Finset.mem_filter.1 hi).2
    simp [Set.indicator_of_mem (Finset.mem_coe.2 hiT), mulVec, dotProduct]
  have h2 : ∀ i ∈ Finset.univ.filter (· ∉ T),
      ((T : Set (Fin N)).indicator y i -
        (Matrix.of ((T : Set (Fin N)).indicator fun i => X i) *ᵥ θ) i) ^ 2 = 0 := by
    intro i hi
    have hiT : i ∉ T := (Finset.mem_filter.1 hi).2
    simp [Set.indicator_of_notMem (mt Finset.mem_coe.1 hiT), mulVec, dotProduct]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
  congr 1
  ext i
  simp

/-- **Linear calibration fits exist.** For every treated set and arm some coefficients are a
linear calibration fit: least squares always has a minimizer, whatever the rank of the design.

Source: derived here from `Cslib.MachineLearning.LeastSquares.exists_rss_le`. -/
theorem exists_isCalibrationFit (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) (z : Fin 2) :
    ∃ θ, IsCalibrationFit y x μ S z θ :=
  exists_rss_le _ _

/-- **Single calibration fits exist.** For every treated set and arm some coefficients are a
single calibration fit.

Source: derived here from `Cslib.MachineLearning.LeastSquares.exists_rss_le`. -/
theorem exists_isSingleCalibrationFit (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) (z : Fin 2) :
    ∃ θ, IsSingleCalibrationFit y x μ S z θ :=
  exists_rss_le _ _

/-- The intercept normal equation of a least-squares fit on the rows of a set of units, when the
column `j₀` is the constant `1`: the residuals over the set sum to zero. -/
private theorem sum_residual_eq_zero {ι : Type*} [Fintype ι] (T : Finset (Fin N))
    (X : Matrix (Fin N) ι ℝ) (j₀ : ι) (hX : ∀ i, X i j₀ = 1) (y : Fin N → ℝ) (θ : ι → ℝ)
    (hθ : ∀ θ', rss (Matrix.of ((T : Set (Fin N)).indicator fun i => X i))
        ((T : Set (Fin N)).indicator y) θ ≤
      rss (Matrix.of ((T : Set (Fin N)).indicator fun i => X i))
        ((T : Set (Fin N)).indicator y) θ') :
    ∑ i ∈ T, (y i - (X *ᵥ θ) i) = 0 := by
  have hn := (normal_iff _ _ _).1 ((rss_le_iff_normal _ _ _).1 hθ)
  have h0 := congrFun hn j₀
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply, Pi.sub_apply, of_apply] at h0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)] at h0
  have h1 : ∀ i ∈ Finset.univ.filter (· ∈ T),
      (T : Set (Fin N)).indicator (fun i => X i) i j₀ * ((T : Set (Fin N)).indicator y i -
        ∑ j, (T : Set (Fin N)).indicator (fun i => X i) i j * θ j) = y i - (X *ᵥ θ) i := by
    intro i hi
    have hiT : i ∈ T := (Finset.mem_filter.1 hi).2
    simp [Set.indicator_of_mem (Finset.mem_coe.2 hiT), hX, mulVec, dotProduct]
  have h2 : ∀ i ∈ Finset.univ.filter (· ∉ T),
      (T : Set (Fin N)).indicator (fun i => X i) i j₀ * ((T : Set (Fin N)).indicator y i -
        ∑ j, (T : Set (Fin N)).indicator (fun i => X i) i j * θ j) = 0 := by
    intro i hi
    have hiT : i ∉ T := (Finset.mem_filter.1 hi).2
    simp [Set.indicator_of_notMem (mt Finset.mem_coe.1 hiT)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero] at h0
  rw [← h0]
  congr 1
  ext i
  simp

/-- **Calibrated predictions are prediction unbiased.** If `θ_z` is a linear calibration fit of
arm `z`, the calibrated predictions of the units of arm `z` sum to their observed outcomes:
`∑_{i ∈ arm S z} μ̂_OLS,z(xᵢ) = ∑_{i ∈ arm S z} yᵢ(z)`, by the normal equation of the intercept.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), Section 3 (prediction unbiasedness "always holds after applying
our procedure due to the inclusion of the intercept terms") and Proposition A.4. -/
theorem sum_calibratedPrediction_eq (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) (θ : Fin 2 → Fin 3 → ℝ) (z : Fin 2)
    (hθ : IsCalibrationFit y x μ S z (θ z)) :
    ∑ i ∈ arm S z, calibratedPrediction μ θ z (x i) = ∑ i ∈ arm S z, y z i := by
  have h := sum_residual_eq_zero (arm S z) (calibrationDesign x μ) 0 (fun i => by
    simp [calibrationDesign]) (y z) (θ z) hθ
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [calibratedPrediction, calibrationDesign, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **Singly calibrated predictions are prediction unbiased.** If `θ_z` is a single calibration
fit of arm `z`, the singly calibrated predictions of the units of arm `z` sum to their observed
outcomes.

Source: derived here, as for `sum_calibratedPrediction_eq`, from the intercept of the singly
calibrated regressions described by P. L. Cohen and C. B. Fogarty, "No-harm calibration for
generalized Oaxaca–Blinder estimators", Biometrika (2024), Section 3. -/
theorem sum_singlyCalibratedPrediction_eq (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (μ : Fin 2 → (Fin k → ℝ) → ℝ) (S : Finset (Fin N)) (θ : Fin 2 → Fin 2 → ℝ) (z : Fin 2)
    (hθ : IsSingleCalibrationFit y x μ S z (θ z)) :
    ∑ i ∈ arm S z, singlyCalibratedPrediction μ θ z (x i) = ∑ i ∈ arm S z, y z i := by
  have h := sum_residual_eq_zero (arm S z) (singleCalibrationDesign x μ z) 0 (fun i => by
    simp [singleCalibrationDesign]) (y z) (θ z) hθ
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [singlyCalibratedPrediction, singleCalibrationDesign, mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-- **Constant propensities give the difference in means.** If `0 < n₁ < N`, the treated set has
`n₁` units and every propensity is `n₁ / N`, the inverse probability weighted estimator is the
difference in means `ȳ_S(1) - ȳ_{Sᶜ}(0)`.

Source: derived here from the estimator `τ̂_ipw` of P. L. Cohen and C. B. Fogarty, "No-harm
calibration for generalized Oaxaca–Blinder estimators", Biometrika (2024), Section 4, and the
difference in means of their Section 2.1. -/
theorem ipwEstimator_const (y : Fin 2 → Fin N → ℝ) (S : Finset (Fin N)) {n₁ : ℕ}
    (hS : S.card = n₁) (h₀ : 0 < n₁) (h₁ : n₁ < N) :
    ipwEstimator y (fun _ => (n₁ : ℝ) / N) S = diffInMeans (y 0) (y 1) S := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (h₀.trans h₁)
  have hn₁ : (0 : ℝ) < n₁ := by exact_mod_cast h₀
  have hc : (Sᶜ).card = N - n₁ := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hn₀ : (0 : ℝ) < ((N - n₁ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h₁
  have hsub : (1 : ℝ) - n₁ / N = ((N - n₁ : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub h₁.le]
    field_simp
  unfold ipwEstimator diffInMeans sampleMean
  dsimp only
  rw [hS, hc, hsub, ← Finset.sum_div, ← Finset.sum_div]
  field_simp

end Cslib.MachineLearning.OaxacaBlinderCalibration
