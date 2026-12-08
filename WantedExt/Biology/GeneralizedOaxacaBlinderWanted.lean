/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Causality.CausalIdentification
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.GeneralizedOaxacaBlinderWanted

open MathlibExt.Probability.Causality MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

local instance assignmentSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤

/-- **Treatment arm.** Arm `1` is the treated set; arm `0` is its complement. -/
def arm {N : ℕ} (S : Finset (Fin N)) (z : Fin 2) : Finset (Fin N) :=
  if z = 1 then S else Sᶜ

/-- **Imputed potential outcome.** Retain an observed outcome and predict a missing potential
outcome. -/
noncomputable def imputedOutcome {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) (z : Fin 2) (i : Fin N) : ℝ :=
  if i ∈ arm S z then y z i else μ z (x i)

/-- **Generalized Oaxaca–Blinder estimator.** The generalized Oaxaca–Blinder imputation
estimator, equation (1). -/
noncomputable def generalizedOaxacaBlinder {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  ate (imputedOutcome y x μ S 0) (imputedOutcome y x μ S 1)

/-- **Prediction unbiasedness.** Prediction unbiasedness is an arm-wise calibration identity, not
an expectation. -/
def predictionUnbiased {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) : Prop :=
  ∀ z, (∑ i ∈ arm S z, μ z (x i)) = ∑ i ∈ arm S z, y z i

/-- **Mean-centered affine predictions.** Affine arm-specific predictions with covariates
centered at the population mean. -/
noncomputable def centeredAffine {N k : ℕ} (x : Fin N → Fin k → ℝ)
    (α : Fin 2 → ℝ) (β : Fin 2 → Fin k → ℝ)
    (z : Fin 2) (v : Fin k → ℝ) : ℝ :=
  α z + ∑ j, β z j * (v j - popMean (fun i => x i j))

/-- **Allocation fraction of an arm.** `n₁ / N` for arm `1` and `(N - n₁) / N` for arm `0`. -/
noncomputable def allocation (N n₁ : ℕ) (z : Fin 2) : ℝ :=
  (if z = 1 then (n₁ : ℝ) else ((N - n₁ : ℕ) : ℝ)) / N

/-- **Empirical error process.** Under complete randomization,
`N^{-1/2} ∑_i f(i) (𝟙(i ∈ arm z) / allocation z - 1)`. -/
noncomputable def errorProcess {N : ℕ} (n₁ : ℕ) (S : Finset (Fin N))
    (z : Fin 2) (f : Fin N → ℝ) : ℝ :=
  (∑ i, f i * ((if i ∈ arm S z then (1 : ℝ) else 0) / allocation N n₁ z - 1)) /
    Real.sqrt N

/-- **Vanishing in probability under complete randomization.** For every `ε > 0`, the
probability under complete randomization with `n₁` treated units that `|R_n| > ε` tends to `0`. -/
def vanishes (N n₁ : ℕ → ℕ) (R : (n : ℕ) → Finset (Fin (N n)) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => randExp (n₁ n) (fun S => if ε < |R n S| then (1 : ℝ) else 0))
    atTop (𝓝 0)

/-- **Uniform assignment law.** The uniform assignment law on treated sets of the specified
size. -/
noncomputable def assignmentLaw (N n₁ : ℕ) : Measure (Finset (Fin N)) :=
  Measure.uniformOfFinset ((univ : Finset (Fin N)).powersetCard n₁)

theorem assignmentLaw_probability (N n₁ : ℕ) (h : n₁ ≤ N) :
    IsProbabilityMeasure (assignmentLaw N n₁) := by
  constructor
  rw [assignmentLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  apply ENNReal.div_self
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ne_zero]
    exact (Nat.choose_pos h).ne'
  · simp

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

end WantedExt.Biology.GeneralizedOaxacaBlinderWanted
