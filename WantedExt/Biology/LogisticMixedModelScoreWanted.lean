/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.RestrictedLikelihood.AverageInformation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace WantedExt.Biology.LogisticMixedModelScoreWanted

open MathlibExt.Probability.Statistics.LinearModel

/-- Given random effects `b`, the phenotypes `yᵢ` are independent Bernoulli with
`logit P(yᵢ = 1) = (X α)ᵢ + Gᵢ β + bᵢ`: the product of these Bernoulli laws. -/
noncomputable def conditionalPhenotypeLaw {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (α : Fin p → ℝ) (G : Fin n → ℝ) (β : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Measure (Fin n → Bool) :=
  Measure.pi (fun i => bernoulliMeasure true false
    (unitInterval.sigmoid ((X *ᵥ α) i + G i * β + b i)))

/-- A PQL state contains fixed effects, random-effect predictions, and variance components. -/
abbrev PqlState (n p K : ℕ) := (Fin p → ℝ) × (Fin n → ℝ) × (Fin K → ℝ)

/-- The null fitted probabilities at a state `(α, b, τ)`: `μᵢ = 1 / (1 + exp (-((X α)ᵢ + bᵢ)))`,
the logistic model with tested-variant coefficient `β = 0`. -/
noncomputable def nullProbability {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : PqlState n p K) : Fin n → ℝ :=
  fun i => Real.sigmoid ((X *ᵥ s.1) i + s.2.1 i)

/-- Working Bernoulli variances on the diagonal. -/
noncomputable def workingWeight {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : PqlState n p K) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => nullProbability X s i * (1 - nullProbability X s i))

/-- The PQL working response `Ỹᵢ = (X α)ᵢ + bᵢ + (yᵢ - μᵢ) / (μᵢ (1 - μᵢ))` for binary observed
phenotypes `yᵢ ∈ {0, 1}`, with `μ` the null fitted probabilities. -/
noncomputable def workingResponse {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → Bool) (s : PqlState n p K) : Fin n → ℝ :=
  fun i => (X *ᵥ s.1) i + s.2.1 i +
    (workingWeight X s i i)⁻¹ * ((if y i then 1 else 0) - nullProbability X s i)

/-- The working covariance `Σ = W⁻¹ + ∑ₖ τₖ Vₖ`, with `W = diag (μᵢ (1 - μᵢ))` the working
weights. -/
noncomputable def workingCovariance {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Fin K → Matrix (Fin n) (Fin n) ℝ) (s : PqlState n p K) :
    Matrix (Fin n) (Fin n) ℝ :=
  (workingWeight X s)⁻¹ + AverageInformation.covarianceAt V s.2.2

/-- The REML scores `scoreₖ = (Ỹᵀ P Vₖ P Ỹ - tr (P Vₖ)) / 2`, with `P` the residual precision of
the working covariance and the working response `Ỹ` and weights held fixed. -/
noncomputable def remlScore {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Fin K → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Bool)
    (s : PqlState n p K) : Fin K → ℝ :=
  let P := AverageInformation.precision X (workingCovariance X V s)
  let u := P *ᵥ workingResponse X y s
  fun k => (u ⬝ᵥ (V k *ᵥ u) - trace (P * V k)) / 2

/-- The average-information matrix `AIₖₗ = Ỹᵀ P Vₖ P Vₗ P Ỹ / 2` of the working linear mixed
model, with `P` the residual precision of the working covariance. -/
noncomputable def aiInformation {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Fin K → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Bool)
    (s : PqlState n p K) : Matrix (Fin K) (Fin K) ℝ :=
  let P := AverageInformation.precision X (workingCovariance X V s)
  let u := P *ᵥ workingResponse X y s
  fun k l => (u ⬝ᵥ (V k *ᵥ (P *ᵥ (V l *ᵥ u)))) / 2

/-- The full AI-REML step `τ' = τ + AI⁻¹ score`, with the total matrix inverse (so a singular
average information gives the zero correction). -/
noncomputable def aiRemlStep {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Fin K → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Bool)
    (s : PqlState n p K) : Fin K → ℝ :=
  s.2.2 + (aiInformation X V y s)⁻¹ *ᵥ remlScore X V y s

/-- One PQL iteration, updating AI-REML variance components, GLS fixed effects,
and the random-effect prediction, before recomputing the working response. -/
noncomputable def pqlStep {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Fin K → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Bool)
    (s : PqlState n p K) : PqlState n p K :=
  let τ := aiRemlStep X V y s
  let B := AverageInformation.covarianceAt V τ
  let S := (workingWeight X s)⁻¹ + B
  let Y := workingResponse X y s
  ((Xᵀ * S⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (S⁻¹ *ᵥ Y)),
    B *ᵥ (AverageInformation.precision X S *ᵥ Y), τ)

/-- The working model has independent `b ~ N(0,B)` and `ε ~ N(0,W⁻¹)` and response
`Xα + b + ε`; this Gaussian approximation is distinct from the binary phenotype law. -/
noncomputable def workingResponseLaw {n p K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Fin K → Matrix (Fin n) (Fin n) ℝ) (s : PqlState n p K) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ((multivariateGaussian 0 (AverageInformation.covarianceAt V s.2.2)).prod
    (multivariateGaussian 0 (workingWeight X s)⁻¹)).map
    (fun z => WithLp.toLp 2 (X *ᵥ s.1) + z.1 + z.2)

/-- The chi-square distribution with one degree of freedom, as a squared standard normal. -/
noncomputable def chiSquareOneReference : Measure ℝ :=
  (gaussianReal 0 1).map (fun z => z ^ 2)

/-- **Logistic mixed-model score test with multiple variance components.**
The derivative at `β = 0` of the log mass of the observed binary phenotype vector under
`conditionalPhenotypeLaw X fit.1 G β (WithLp.toLp 2 fit.2.1)` is `Gᵀ(y - π̂₀)`.
This product Bernoulli law expresses the logistic model and conditional independence.
The random-effect law `multivariateGaussian 0 (AverageInformation.covarianceAt V fit.2.2)`
is used in the working response law. A converged PQL run using AI-REML yields the shared
null fit. The score is `Gᵀ(y - π̂₀)`, and its
estimated null variance is `GᵀP̂G`. The normalized squared score is referred to chi-square one;
the distributional equality below concerns the frozen Gaussian working model.

The hypotheses require a nonempty sample, at least one variance component (`K > 0`), covariates
including an intercept, nonnegative
variance components, positive-semidefinite relatedness matrices, nonsingular
GLS matrices, nonsingular average information along the run and at its limit, and convergence
of the stated full-step iteration while retaining nonnegative variance components. This is an
admissible full-step AI-REML instance; no universal convergence or exact finite-sample
chi-square law for binary outcomes is asserted.
A positive denominator restricts testing to identifiable variants. The same fitted `P̂`
and residual vector serve every variant. The quadratic-form expansion records the computation
underlying the source's `O(n²)` per-variant cost remark; operation counts are not formalized.

Source: H. Chen, C. Wang, M. P. Conomos et al., *Control for population structure and
relatedness for binary traits in genetic association studies via logistic mixed models*,
The American Journal of Human Genetics 98 (2016), 653–666,
https://doi.org/10.1016/j.ajhg.2016.02.012, Material and Methods, “Logistic Mixed Models
and Score Tests”, Equation 1 and score-test formulas, and Appendix A. -/
public theorem_wanted logisticMixedModelScoreTest {n p K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (X : Matrix (Fin n) (Fin p) ℝ) (V : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Bool) (h_intercept : ∃ j, ∀ i, X i j = 1)
    (h_relatedness : ∀ k, (V k).PosSemidef)
    (states : ℕ → PqlState n p K) (fit : PqlState n p K)
    (h_iteration : ∀ t, states (t + 1) = pqlStep X V y (states t))
    (h_convergence : Tendsto states atTop (𝓝 fit))
    (h_components : ∀ k, 0 ≤ fit.2.2 k)
    (h_run_components : ∀ t k, 0 ≤ (states t).2.2 k)
    (h_gls : IsUnit (Xᵀ * (workingCovariance X V fit)⁻¹ * X).det)
    (h_ai : ∀ t, IsUnit (aiInformation X V y (states t)).det)
    (h_fit_ai : IsUnit (aiInformation X V y fit).det) :
    let S := workingCovariance X V fit
    let P := AverageInformation.precision X S
    let Y := workingResponse X y fit
    let r := fun i => (if y i then (1 : ℝ) else 0) - nullProbability X fit i
    let μ := workingResponseLaw X V fit
    fit.1 = (Xᵀ * S⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (S⁻¹ *ᵥ Y)) ∧
    fit.2.1 = AverageInformation.covarianceAt V fit.2.2 *ᵥ (P *ᵥ Y) ∧
    μ = multivariateGaussian (WithLp.toLp 2 (X *ᵥ fit.1)) S ∧
    P * X = 0 ∧ P * S * P = P ∧
    ∀ G : Fin n → ℝ, 0 < G ⬝ᵥ (P *ᵥ G) →
      HasDerivAt (fun β : ℝ => Real.log
        ((conditionalPhenotypeLaw X fit.1 G β (WithLp.toLp 2 fit.2.1)) {y}).toReal)
        (G ⬝ᵥ r) 0 ∧
      G ⬝ᵥ r = G ⬝ᵥ (P *ᵥ Y) ∧
      (G ⬝ᵥ r) ^ 2 / (G ⬝ᵥ (P *ᵥ G)) =
        (G ⬝ᵥ (P *ᵥ Y)) ^ 2 / (G ⬝ᵥ (P *ᵥ G)) ∧
      variance (fun z : EuclideanSpace ℝ (Fin n) => G ⬝ᵥ (P *ᵥ z)) μ =
        G ⬝ᵥ (P *ᵥ G) ∧
      μ.map (fun z : EuclideanSpace ℝ (Fin n) => (G ⬝ᵥ (P *ᵥ z)) ^ 2 / (G ⬝ᵥ (P *ᵥ G))) =
        chiSquareOneReference ∧
      G ⬝ᵥ (P *ᵥ G) = ∑ i, ∑ j, G i * P i j * G j

end WantedExt.Biology.LogisticMixedModelScoreWanted
