/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib

/-!
# Reverse two-stage least squares and its adjusted coefficient-of-determination correction
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace WantedExt.Biology.StatisticalGenetics.ReverseTwoStageLeastSquaresWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open MathlibExt.Probability.Statistics.LinearModel (olsEstimator)

/-- The two observed samples: exposure and instruments in the first, outcome and instruments
in the second. -/
structure TwoSampleData (n₁ n₂ p : ℕ) where
  x₁ : Fin n₁ → ℝ
  Z₁ : Matrix (Fin n₁) (Fin p) ℝ
  y₂ : Fin n₂ → ℝ
  Z₂ : Matrix (Fin n₂) (Fin p) ℝ

/-- Regress the outcome sample on its instruments, predict outcomes in the exposure sample,
then regress those predictions on the observed exposures. -/
noncomputable def reverseSlope {n₁ n₂ p : ℕ} (d : TwoSampleData n₁ n₂ p) : ℝ :=
  dotProduct d.x₁ (d.Z₁.mulVec (olsEstimator d.Z₂ d.y₂)) / dotProduct d.x₁ d.x₁

/-- The ratio `(ε ⬝ᵥ ε) / (x ⬝ᵥ x)` of the squared norm of the first-stage structural errors to
the squared norm of the exposures: the unexplained exposure fraction. -/
noncomputable def unexplainedFraction {n : ℕ} (x ε : Fin n → ℝ) : ℝ :=
  dotProduct ε ε / dotProduct x x

/-- No-intercept, uncentered adjusted first-stage coefficient of determination with `p`
predictors. The degrees of freedom are `n` and `n - p`. -/
noncomputable def adjustedRSquared {n p : ℕ} (x : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  1 - (1 - dotProduct x (Z.mulVec (olsEstimator Z x)) / dotProduct x x) *
    (n : ℝ) / ((n : ℝ) - (p : ℝ))

/-- The two samples read off the observation maps `W`: exposure and instruments evaluated at the
points `W (0, i) ω` for `i < n₁`, outcome and instruments evaluated at the points `W (1, i) ω`
for `i < n₂`. -/
def sampleData {Ω S : Type*} (n₁ n₂ p : ℕ) (X Y : Ω → ℝ) (Z : Ω → Fin p → ℝ)
    (W : Fin 2 × ℕ → S → Ω) (ω : S) : TwoSampleData n₁ n₂ p where
  x₁ i := X (W (0, i.val) ω)
  Z₁ i j := Z (W (0, i.val) ω) j
  y₂ i := Y (W (1, i.val) ω)
  Z₂ i j := Z (W (1, i.val) ω) j

/-- First-stage structural errors in the exposure sample. -/
def sampleErrors {Ω S : Type*} (n : ℕ) (ε : Ω → ℝ)
    (W : Fin 2 × ℕ → S → Ω) (ω : S) : Fin n → ℝ :=
  fun i => ε (W (0, i.val) ω)

/-- The variance `(Var(θ ε + ξ) / n₂ + θ² Var(ε) / n₁) / R₂` under `μ`, the population limit of
Equation (7): the leading variance of the corrected estimator, combining outcome-regression
uncertainty and the exposure-sample signal/error cross term (see
`reverse_two_stage_least_squares`). -/
noncomputable def correctedVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (θ R₂ : ℝ) (ε ξ : Ω → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (variance (fun ω => θ * ε ω + ξ ω) μ / (n₂ : ℝ) +
    θ ^ 2 * variance ε μ / (n₁ : ℝ)) / R₂

/-- **Reverse two-stage least squares and its adjusted-`R²` correction.**
The common population obeys `X = Z β + ε` and `Y = θ X + ξ`. The prerequisite observational
moment model represents the second equation with zero intercept; its scalar instrument is the
first-stage signal `Z β`, not an individual SNP. Exposure, outcome, and each instrument coordinate
have population mean zero and variance one. The errors are mean-zero normal and their pair is
independent of the instrument vector; their mutual covariance is unrestricted.

The instrument dimension is fixed. Independent observations in both samples have the same
population law; both sample sizes tend to infinity, with no restriction on their relative
growth. Positive first-stage signal variance, positive error variances, a positive-definite
instrument second-moment matrix, and finite fourth moments of the instruments are regularity
conditions. Integrability of the finite-sample
reverse slopes is stated explicitly so null unbiasedness is an ordinary expectation.
The OLS estimate `olsEstimator` is zero on singular designs. Population positive definiteness gives
asymptotically full rank. Adjustment uses `n₁ > p` and the no-intercept, uncentered
regression convention; population mean zero does not require sample means to vanish.

The conclusions are Equation (4), exact null unbiasedness, convergence of the unexplained
fraction to `1 - R²`, attenuation to `θ R²`, convergence of adjusted `R²` to population `R²`,
and consistency and asymptotic normality of both the structural-error correction and its
adjusted-`R²` implementation. The normalizing variance includes
`θ² Var(ε) / (n₁ R²)`, the contribution of the exposure-sample signal/error cross term;
the other contribution is `Var(θ ε + ξ) / (n₂ R²)`. The normalizing variance
`correctedVariance` is the population limit of Equation (7). No exact finite-sample unbiasedness of
the corrected estimator is asserted.

Source: L. Fang and W. Pan, "A Modification to Two-Stage Least Squares With Genetic
Applications", Statistics in Medicine (2025), Section 2, Equations (1)–(4) and (7), and Theorem 1,
https://doi.org/10.1002/sim.70308. -/
public theorem_wanted reverse_two_stage_least_squares
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℕ) (M : LinearMomentModel μ) (Z : Ω → Fin p → ℝ) (β : Fin p → ℝ)
    (ε : Ω → ℝ) (σe₂ σξ₂ : ℝ≥0)
    (hIntercept : M.intercept = 0)
    (hSignal : ∀ ω, M.instrument ω = dotProduct (Z ω) β)
    (hFirstStage : ∀ ω, M.exposure ω = M.instrument ω + ε ω)
    (hZ : Measurable Z) (hε : Measurable ε)
    (hX : Measurable M.exposure) (hY : Measurable M.outcome)
    (hξ : Measurable M.residual)
    (hZFourth : ∀ j, MemLp (fun ω => Z ω j) 4 μ)
    (hZMean : ∀ j, ∫ ω, Z ω j ∂μ = 0)
    (hZVar : ∀ j, variance (fun ω => Z ω j) μ = 1)
    (hXMean : ∫ ω, M.exposure ω ∂μ = 0)
    (hXVar : variance M.exposure μ = 1)
    (hYMean : ∫ ω, M.outcome ω ∂μ = 0)
    (hYVar : variance M.outcome μ = 1)
    (hεLaw : HasLaw ε (gaussianReal 0 σe₂) μ)
    (hξLaw : HasLaw M.residual (gaussianReal 0 σξ₂) μ)
    (hεVar : 0 < σe₂) (hξVar : 0 < σξ₂)
    (hExogeneity : IndepFun Z (fun ω => (ε ω, M.residual ω)) μ)
    (hGram : Matrix.PosDef (fun i j => ∫ ω, Z ω i * Z ω j ∂μ))
    (hRelevance : 0 < variance M.instrument μ)
    (W : Fin 2 × ℕ → S → Ω)
    (hSamples : ∀ i, MeasurePreserving (W i) ν μ)
    (hIndependent : iIndepFun W ν)
    (n₁ n₂ : ℕ → ℕ)
    (hSize₁ : ∀ k, p < n₁ k) (hSize₂ : ∀ k, p < n₂ k)
    (hGrowth₁ : Tendsto n₁ atTop atTop) (hGrowth₂ : Tendsto n₂ atTop atTop)
    (hIntegrable : ∀ k, Integrable (fun ω => reverseSlope
      (sampleData (n₁ k) (n₂ k) p M.exposure M.outcome Z W ω)) ν) :
    let d := fun k ω => sampleData (n₁ k) (n₂ k) p M.exposure M.outcome Z W ω
    let e := fun k ω => sampleErrors (n₁ k) ε W ω
    let θ := M.coefficient
    let R₂ := variance M.instrument μ
    let θhat := fun k ω => reverseSlope (d k ω)
    let κ := fun k ω => unexplainedFraction (d k ω).x₁ (e k ω)
    let rAdj := fun k ω => adjustedRSquared (d k ω).x₁ (d k ω).Z₁
    let θoracle := fun k ω => θhat k ω / (1 - κ k ω)
    let θadj := fun k ω => θhat k ω / rAdj k ω
    let v := fun k => correctedVariance μ θ R₂ ε M.residual (n₁ k) (n₂ k)
    (∀ k, ∀ᵐ ω ∂ν,
      dotProduct (d k ω).x₁ (d k ω).x₁ ≠ 0 ∧
      θhat k ω = θ - θ * κ k ω -
        θ * dotProduct ((d k ω).Z₁.mulVec β) (e k ω) /
          dotProduct (d k ω).x₁ (d k ω).x₁ +
        dotProduct (d k ω).x₁ ((d k ω).Z₁.mulVec
          (olsEstimator (d k ω).Z₂ (d k ω).y₂ - θ • β)) /
          dotProduct (d k ω).x₁ (d k ω).x₁) ∧
    (θ = 0 → ∀ k, ∫ ω, θhat k ω ∂ν = 0) ∧
    TendstoInMeasure ν κ atTop (fun _ => 1 - R₂) ∧
    TendstoInMeasure ν θhat atTop (fun _ => θ * R₂) ∧
    TendstoInMeasure ν rAdj atTop (fun _ => R₂) ∧
    TendstoInMeasure ν θoracle atTop (fun _ => θ) ∧
    TendstoInMeasure ν θadj atTop (fun _ => θ) ∧
    TendstoInDistribution (fun k ω => (θoracle k ω - θ) / Real.sqrt (v k))
      atTop (fun x : ℝ => x) (fun _ => ν) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun k ω => (θadj k ω - θ) / Real.sqrt (v k))
      atTop (fun x : ℝ => x) (fun _ => ν) (gaussianReal 0 1)

end WantedExt.Biology.StatisticalGenetics.ReverseTwoStageLeastSquaresWanted
