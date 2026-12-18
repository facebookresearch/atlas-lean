/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Regression.OaxacaBlinderCalibration
public import MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.GeneralizedOaxacaBlinderWanted

open MathlibExt.Probability.Causality MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
open Cslib.MachineLearning.OaxacaBlinderCalibration
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal

local instance assignmentSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤

/-- **Prediction unbiasedness.** For both arms `z`,
`∑_{i ∈ arm S z} μ z (x i) = ∑_{i ∈ arm S z} y z i`: an arm-wise calibration identity, not an
expectation. -/
def predictionUnbiased {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) : Prop :=
  ∀ z, (∑ i ∈ arm S z, μ z (x i)) = ∑ i ∈ arm S z, y z i

/-- **Vanishing in probability under complete randomization.** For every `ε > 0`, the
probability under complete randomization with `n₁` treated units that `|R_n| > ε` tends to `0`. -/
def vanishes (N n₁ : ℕ → ℕ) (R : (n : ℕ) → Finset (Fin (N n)) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => randExp (n₁ n) (fun S => if ε < |R n S| then (1 : ℝ) else 0))
    atTop (𝓝 0)

/-- **Model standardization and residual expansion of the generalized Oaxaca–Blinder
estimator.** Generalized Oaxaca–Blinder imputation, model standardization under prediction
unbiasedness, and its residual expansion under complete randomization. Fitted prediction
functions may depend on the assignment; reference prediction functions are deterministic.
Constant arm means recover the difference in means. Mean-centered affine fits satisfying
prediction unbiasedness recover the intercept contrast, including Lin's separate-arm OLS
fits with intercepts (the intercept normal equations give the stated calibration).

With nonvanishing allocation, stability, calibration and a vanishing error process, the
scaled estimation error has the centered arm-residual expansion stated below. For
consistency, the residual mean-square condition `MSE_N(μ̇_z) / N → 0` is made explicit,
as in the consistency condition of Guo and Basse, Theorem 2; it is automatic under the
bounded fourth moments in the Gaussian refinement. Limiting means and covariances refer
to `(y(0), y(1), μ̇₀(x), μ̇₁(x))`; covariances use divisor `N`, which has the same limit
as divisor `N - 1`. The limiting variance is
`V₁ / p₁ + V₀ / p₀ - (V₁ + V₀ - 2 C₀₁)` for the reference residuals. A zero variance
allows a degenerate Gaussian; a positive variance gives a law with null singletons.

Sources: K. Guo and G. Basse, "The generalized Oaxaca–Blinder estimator", Journal of the
American Statistical Association (2023), https://doi.org/10.1080/01621459.2021.1941053;
P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), https://doi.org/10.1093/biomet/asad036, equation (1)
and Assumptions 1–5. -/
public theorem_wanted generalized_oaxaca_blinder
    (N n₁ : ℕ → ℕ) (k : ℕ)
    (x : (n : ℕ) → Fin (N n) → Fin k → ℝ)
    (y : (n : ℕ) → Fin 2 → Fin (N n) → ℝ)
    (μhat : (n : ℕ) → Finset (Fin (N n)) → Fin 2 → (Fin k → ℝ) → ℝ)
    (μdot : ℕ → Fin 2 → (Fin k → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    (∀ n S, predictionUnbiased (y n) (x n) (μhat n S) S →
      generalizedOaxacaBlinder (y n) (x n) (μhat n S) S =
        ate (fun i => μhat n S 0 (x n i)) (fun i => μhat n S 1 (x n i))) ∧
    (∀ n (S : Finset (Fin (N n))), S.Nonempty → Sᶜ.Nonempty →
      generalizedOaxacaBlinder (y n) (x n)
        (fun z _ => sampleMean (y n z) (arm S z)) S =
          diffInMeans (y n 0) (y n 1) S) ∧
    (∀ n S (α : Fin 2 → ℝ) (β : Fin 2 → Fin k → ℝ), 0 < N n →
      predictionUnbiased (y n) (x n) (centeredAffine (x n) α β) S →
      generalizedOaxacaBlinder (y n) (x n) (centeredAffine (x n) α β) S = α 1 - α 0) ∧
    (∀ (hSize : ∀ n, 0 < n₁ n ∧ n₁ n < N n)
      (hGrowth : Tendsto N atTop atTop)
      (hAllocation : ∀ z, 0 < p z ∧ p z < 1)
      (hAllocationLimit : ∀ z,
        Tendsto (fun n => allocation (N n) (n₁ n) z) atTop (𝓝 (p z)))
      (hCalibration : ∀ n S, S.card = n₁ n →
        predictionUnbiased (y n) (x n) (μhat n S) S)
      (hStability : ∀ z, vanishes N n₁ (fun n S => Real.sqrt
        (popMean (fun i => (μdot n z (x n i) - μhat n S z (x n i)) ^ 2))))
      (hErrorProcess : ∀ z, vanishes N n₁ (fun n S =>
        errorProcess (n₁ n) S z (fun i => μdot n z (x n i)) -
        errorProcess (n₁ n) S z (fun i => μhat n S z (x n i)))),
      let residual : (n : ℕ) → Fin 2 → Fin (N n) → ℝ :=
        fun n z i => y n z i - μdot n z (x n i)
      let estimationError := fun n S =>
        generalizedOaxacaBlinder (y n) (x n) (μhat n S) S - ate (y n 0) (y n 1)
      let linearTerm := fun n S =>
        (sampleMean (residual n 1) S - popMean (residual n 1)) -
        (sampleMean (residual n 0) Sᶜ - popMean (residual n 0))
      let v : (n : ℕ) → Fin 4 → Fin (N n) → ℝ := fun n a i =>
        ![y n 0 i, y n 1 i, μdot n 0 (x n i), μdot n 1 (x n i)] a
      vanishes N n₁ (fun n S => Real.sqrt (N n) *
        (estimationError n S - linearTerm n S)) ∧
      ((∀ z, Tendsto (fun n => popMean (fun i => (residual n z i) ^ 2) / N n)
          atTop (𝓝 0)) → vanishes N n₁ estimationError) ∧
      (∀ (m : Fin 4 → ℝ) (cov : Fin 4 → Fin 4 → ℝ)
        (hMeans : ∀ a, Tendsto (fun n => popMean (v n a)) atTop (𝓝 (m a)))
        (hCovariances : ∀ a b, Tendsto (fun n => popMean (fun i =>
          (v n a i - popMean (v n a)) * (v n b i - popMean (v n b))))
            atTop (𝓝 (cov a b)))
        (hFourthMoments : ∃ C : ℝ, ∀ n a, popMean (fun i => (v n a i) ^ 4) ≤ C),
        let V₀ := cov 0 0 - cov 0 2 - cov 2 0 + cov 2 2
        let V₁ := cov 1 1 - cov 1 3 - cov 3 1 + cov 3 3
        let C₀₁ := cov 0 1 - cov 0 3 - cov 2 1 + cov 2 3
        let sigmaSq := V₁ / p 1 + V₀ / p 0 - (V₁ + V₀ - 2 * C₀₁)
        letI : ∀ n, IsProbabilityMeasure (assignmentLaw (N n) (n₁ n)) :=
          fun n => assignmentLaw_probability (N n) (n₁ n) (hSize n).2.le
        0 ≤ sigmaSq ∧
        TendstoInDistribution (fun n S => Real.sqrt (N n) * estimationError n S)
          atTop id (fun n => assignmentLaw (N n) (n₁ n))
          (gaussianReal 0 sigmaSq.toNNReal) ∧
        (0 < sigmaSq → NullSingletonClass (gaussianReal 0 sigmaSq.toNNReal))))

/-- **No-harm linear calibration of generalized Oaxaca–Blinder estimators.** In the completely
randomized experiment and asymptotic regime of `generalized_oaxaca_blinder`: `0 < n₁ < N`,
`N → ∞`, allocation fractions with limits `p_z ∈ (0, 1)`; fitted prediction functions `μ̂_z`
(depending on the assignment) that are stable around deterministic `μ̇_z` and have vanishing
error processes (Assumptions 1 and 2); limiting means `m` and covariances `cov` of
`(y(0), y(1), μ̇₀(x), μ̇₁(x))`, with divisor `N` (Assumption 4); bounded fourth moments
(Assumption 5); and design nondegeneracy, a nonsingular limiting covariance matrix of the
pseudo-features `(μ̇₀(x), μ̇₁(x))`. Prediction unbiasedness of `μ̂_z` (Assumption 3) is not
assumed. Let the coefficients `θcal` be least-squares linear calibration fits of each arm on an
intercept, `μ̂₀` and `μ̂₁` (`IsCalibrationFit`), the coefficients `θGB` least-squares fits of
arm `z` on an intercept and `μ̂_z` alone (`IsSingleCalibrationFit`), and the coefficients `γ`
a maximum-likelihood logistic regression of the treatment indicators on an intercept, `μ̂₀`
and `μ̂₁` (`IsPropensityFit`) whenever one exists, and arbitrary otherwise. Write `τ̂_cal`,
`τ̂_GBcal` and `τ̂_gOB` for the generalized Oaxaca–Blinder estimators of the calibrated, singly
calibrated and original predictions, `τ̂_unadj` for the difference in means, `τ̂_ipw` for the
inverse probability weighted estimator with the fitted propensities, and `τ` for the average
treatment effect. Under complete randomization:

* (Theorem 1) `N^{1/2} (τ̂_cal - τ)` converges in distribution to a Gaussian `N(0, v_cal)`, and
  `N^{1/2} (τ̂_unadj - τ)` to a Gaussian `N(0, v)` with `v_cal ≤ v`;
* (Theorem 2) `N^{1/2} (τ̂_GBcal - τ)` converges in distribution to a Gaussian `N(0, v)` with
  `v_cal ≤ v`; if moreover the `μ̂_z` are prediction unbiased for every assignment, so does
  `N^{1/2} (τ̂_gOB - τ)`;
* (Theorem 3) `N^{1/2} (τ̂_cal - τ̂_ipw)` vanishes in probability.

The asymptotic variance of an estimator is the variance of the Gaussian limit of its scaled
error, which may be `0` (a point mass); each comparison asserts the Gaussian limit of the
compared estimator as well. The source does not treat a zero limiting variance: it assumes
positive definite limiting covariance matrices (Appendix B). Nor does it prove the central limit
theorem of the singly calibrated estimator in this finite-population model; its Theorem 2
presupposes it. Calibration fits always exist (`exists_isCalibrationFit`,
`exists_isSingleCalibrationFit`) but may not be unique; the statement quantifies over every
choice.

Source: P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), https://doi.org/10.1093/biomet/asad036, read as
arXiv:2012.09246v3: Theorems 1, 2 and 3 with Assumptions 1, 2, 4 and 5 of Section 2,
equation (2) and the inverse probability weighted estimator of Section 4; design nondegeneracy
is the positive definite limiting covariance that its Appendix B assumes, for `(μ̇₀, μ̇₁)`, as in
the proof of its Lemma A.3. -/
public theorem_wanted no_harm_linear_calibration
    (N n₁ : ℕ → ℕ) (k : ℕ)
    (x : (n : ℕ) → Fin (N n) → Fin k → ℝ)
    (y : (n : ℕ) → Fin 2 → Fin (N n) → ℝ)
    (μhat : (n : ℕ) → Finset (Fin (N n)) → Fin 2 → (Fin k → ℝ) → ℝ)
    (μdot : ℕ → Fin 2 → (Fin k → ℝ) → ℝ) (p : Fin 2 → ℝ)
    (m : Fin 4 → ℝ) (cov : Fin 4 → Fin 4 → ℝ)
    (θcal : (n : ℕ) → Finset (Fin (N n)) → Fin 2 → Fin 3 → ℝ)
    (θGB : (n : ℕ) → Finset (Fin (N n)) → Fin 2 → Fin 2 → ℝ)
    (γ : (n : ℕ) → Finset (Fin (N n)) → Fin 3 → ℝ)
    (hSize : ∀ n, 0 < n₁ n ∧ n₁ n < N n)
    (hGrowth : Tendsto N atTop atTop)
    (hAllocation : ∀ z, 0 < p z ∧ p z < 1)
    (hAllocationLimit : ∀ z,
      Tendsto (fun n => allocation (N n) (n₁ n) z) atTop (𝓝 (p z)))
    (hStability : ∀ z, vanishes N n₁ (fun n S => Real.sqrt
      (popMean (fun i => (μdot n z (x n i) - μhat n S z (x n i)) ^ 2))))
    (hErrorProcess : ∀ z, vanishes N n₁ (fun n S =>
      errorProcess (n₁ n) S z (fun i => μdot n z (x n i)) -
      errorProcess (n₁ n) S z (fun i => μhat n S z (x n i)))) :
    let v : (n : ℕ) → Fin 4 → Fin (N n) → ℝ := fun n a i =>
      ![y n 0 i, y n 1 i, μdot n 0 (x n i), μdot n 1 (x n i)] a
    ∀ (hMeans : ∀ a, Tendsto (fun n => popMean (v n a)) atTop (𝓝 (m a)))
      (hCovariances : ∀ a b, Tendsto (fun n => popMean (fun i =>
        (v n a i - popMean (v n a)) * (v n b i - popMean (v n b)))) atTop (𝓝 (cov a b)))
      (hFourthMoments : ∃ C : ℝ, ∀ n a, popMean (fun i => (v n a i) ^ 4) ≤ C)
      (hDesign : cov 2 2 * cov 3 3 - cov 2 3 * cov 3 2 ≠ 0)
      (hθcal : ∀ n S z, IsCalibrationFit (y n) (x n) (μhat n S) S z (θcal n S z))
      (hθGB : ∀ n S z, IsSingleCalibrationFit (y n) (x n) (μhat n S) S z (θGB n S z))
      (hγ : ∀ n S, (∃ γ', IsPropensityFit (x n) (μhat n S) S γ') →
        IsPropensityFit (x n) (μhat n S) S (γ n S)),
    let τ := fun n => ate (y n 0) (y n 1)
    let cal := fun n (S : Finset (Fin (N n))) =>
      generalizedOaxacaBlinder (y n) (x n) (calibratedPrediction (μhat n S) (θcal n S)) S
    let singlyCal := fun n (S : Finset (Fin (N n))) =>
      generalizedOaxacaBlinder (y n) (x n) (singlyCalibratedPrediction (μhat n S) (θGB n S)) S
    let uncal := fun n (S : Finset (Fin (N n))) =>
      generalizedOaxacaBlinder (y n) (x n) (μhat n S) S
    let unadj := fun n (S : Finset (Fin (N n))) => diffInMeans (y n 0) (y n 1) S
    let ipw := fun n (S : Finset (Fin (N n))) =>
      ipwEstimator (y n) (fittedPropensity (x n) (μhat n S) (γ n S)) S
    letI : ∀ n, IsProbabilityMeasure (assignmentLaw (N n) (n₁ n)) :=
      fun n => assignmentLaw_probability (N n) (n₁ n) (hSize n).2.le
    ∃ vcal : ℝ≥0,
      TendstoInDistribution (fun n S => Real.sqrt (N n) * (cal n S - τ n)) atTop id
        (fun n => assignmentLaw (N n) (n₁ n)) (gaussianReal 0 vcal) ∧
      (∃ vunadj : ℝ≥0,
        TendstoInDistribution (fun n S => Real.sqrt (N n) * (unadj n S - τ n)) atTop id
          (fun n => assignmentLaw (N n) (n₁ n)) (gaussianReal 0 vunadj) ∧ vcal ≤ vunadj) ∧
      (∃ vGB : ℝ≥0,
        TendstoInDistribution (fun n S => Real.sqrt (N n) * (singlyCal n S - τ n)) atTop id
          (fun n => assignmentLaw (N n) (n₁ n)) (gaussianReal 0 vGB) ∧ vcal ≤ vGB) ∧
      ((∀ n S, S.card = n₁ n → predictionUnbiased (y n) (x n) (μhat n S) S) →
        ∃ vgOB : ℝ≥0,
          TendstoInDistribution (fun n S => Real.sqrt (N n) * (uncal n S - τ n)) atTop id
            (fun n => assignmentLaw (N n) (n₁ n)) (gaussianReal 0 vgOB) ∧ vcal ≤ vgOB) ∧
      vanishes N n₁ (fun n S => Real.sqrt (N n) * (cal n S - ipw n S))

end WantedExt.Biology.GeneralizedOaxacaBlinderWanted
