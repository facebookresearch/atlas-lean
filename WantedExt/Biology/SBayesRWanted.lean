/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Posterior

/-! # SBayesR likelihood and Bayesian hierarchy -/

@[expose] public section

namespace WantedExt.Biology.SBayesRWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Probability.FiniteProbability

/-- Marker effects, effect variance, and residual variance. -/
abbrev State (p : ℕ) := (Fin p → ℝ) × ℝ × ℝ

/-- The BayesR prior of one marker effect given the effect variance `v`: the mixture
`∑ c, π c • N(0, γ c * v)` of centered Gaussians, with weights `π c` and variance multipliers
`γ c`; a component with `γ c * v = 0` is the point mass at `0`. Negative weights are read as `0`
(`ENNReal.ofReal`) and negative variances as `0` (`Real.toNNReal`). -/
noncomputable def markerPrior {C : ℕ} (π γ : Fin C → ℝ) (v : ℝ) : Measure ℝ :=
  ∑ c, ENNReal.ofReal (π c) • gaussianReal 0 (Real.toNNReal (γ c * v))

/-- Scaled inverse-chi-square law with positive real degrees of freedom `ν` and scale `s`:
its reciprocal has Gamma shape `ν/2` and rate `νs/2`. -/
noncomputable def scaledInvChiSquare (ν s : ℝ) : Measure ℝ :=
  (gammaMeasure (ν / 2) (ν * s / 2)).map (fun x => x⁻¹)

/-- The diagonal square root of a positive Gram diagonal. -/
noncomputable def halfDiag {p : ℕ} (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal (fun j => Real.sqrt (d j))

/-- The diagonal matrix with entries `(Real.sqrt (d j))⁻¹`: `D⁻¹ᐟ²`, the inverse of
`halfDiag d`, when every `d j` is positive; an entry with `d j ≤ 0` is `0`. -/
noncomputable def invHalfDiag {p : ℕ} (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal (fun j => (Real.sqrt (d j))⁻¹)

/-- The summary-statistic likelihood with a supplied diagonal `d` and LD matrix `B`: given
`θ = (β, σ²β, σ²ε)`, the multivariate Gaussian law `N(D⁻¹ᐟ² B D¹ᐟ² β, σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²)`
with `D¹ᐟ² = halfDiag d` and `D⁻¹ᐟ² = invHalfDiag d`. A negative `σ²ε` is read as `0`, and for
a covariance that is not positive semidefinite `multivariateGaussian` is the point mass at the
mean. -/
noncomputable def referenceLikelihood {p : ℕ} (d : Fin p → ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) : Kernel (State p) (EuclideanSpace ℝ (Fin p)) where
  toFun θ := multivariateGaussian
    (toEuclideanLin (invHalfDiag d * B * halfDiag d) (toLp 2 θ.1))
    ((max θ.2.2 0) • (invHalfDiag d * B * invHalfDiag d))
  measurable' := by fun_prop

instance {p : ℕ} (d : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ) :
    IsMarkovKernel (referenceLikelihood d B) := by
  constructor
  intro θ
  change IsProbabilityMeasure (multivariateGaussian _ _)
  infer_instance

/-- Keep every Gibbs coordinate except the selected marker or variance. -/
noncomputable def retain {p : ℕ} (j : Fin (p + 2)) (θ : State p) : State p :=
  if h : j.val < p then (Function.update θ.1 ⟨j.val, h⟩ 0, θ.2)
  else if j.val = p then (θ.1, 0, θ.2.2) else (θ.1, θ.2.1, 0)

/-- The deterministic observation of all coordinates retained by a Gibbs update. -/
noncomputable def retainKernel {p : ℕ} (j : Fin (p + 2)) : Kernel (State p) (State p) :=
  Kernel.deterministic (retain j) (by unfold retain; split_ifs <;> fun_prop)

instance {p : ℕ} (j : Fin (p + 2)) : IsMarkovKernel (retainKernel j) := by
  unfold retainKernel
  infer_instance

/-- Resample the selected coordinate from its full conditional under the target measure. -/
noncomputable def gibbsUpdate {p : ℕ} (μ : Measure (State p)) [IsFiniteMeasure μ]
    (j : Fin (p + 2)) : Kernel (State p) (State p) :=
  (retainKernel j)†μ ∘ₖ retainKernel j

/-- The Bayesian inference statement for a prior `μ` and a likelihood kernel `κ`: with `ℓ θ b`
the density of `κ θ` with respect to `κ (0, 1, 1)` (the likelihood at zero effects and unit
variances) and `Z b = ∫⁻ ℓ θ b ∂μ`, for almost every `b` under the prior predictive `κ ∘ₘ μ`:
`0 < Z b < ∞`; the posterior `(κ†μ) b` is `μ` with density `ℓ θ b / Z b`, and so is its marginal
on the marker effects; and for each coordinate `j` (each marker effect and both variances)
`gibbsUpdate ((κ†μ) b) j` leaves the posterior invariant and, almost surely, leaves every other
coordinate unchanged. -/
noncomputable def inferenceSpec {p : ℕ} (μ : Measure (State p)) [IsProbabilityMeasure μ]
    (κ : Kernel (State p) (EuclideanSpace ℝ (Fin p))) [IsMarkovKernel κ] : Prop :=
  let ℓ := κ.rnDeriv (Kernel.const (State p) (κ (0, 1, 1)))
  let Z := fun b => ∫⁻ θ, ℓ θ b ∂μ
  ∀ᵐ b ∂(κ ∘ₘ μ),
    0 < Z b ∧ Z b < ∞ ∧
    (κ†μ) b = μ.withDensity (fun θ => ℓ θ b / Z b) ∧
    ((κ†μ) b).map Prod.fst =
      (μ.withDensity (fun θ => ℓ θ b / Z b)).map Prod.fst ∧
    (∀ j : Fin (p + 2),
      gibbsUpdate ((κ†μ) b) j ∘ₘ (κ†μ) b = (κ†μ) b ∧
      ∀ᵐ θ ∂(κ†μ) b,
        (gibbsUpdate ((κ†μ) b) j θ).map (retain j) = Measure.dirac (retain j θ))

/-- Iteration-level SNP heritability, using the sample variance with divisor `n - 1`. -/
noncomputable def snpHeritability {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (θ : State p) : ℝ :=
  sampleVarUnbiased (X *ᵥ θ.1) / (sampleVarUnbiased (X *ᵥ θ.1) + θ.2.2)

/-- **SBayesR summary-statistic likelihood and BayesR hierarchy.** For centered genotype
columns with positive squared lengths, the marginal estimates transform the working
regression `y = Xβ + ε`, `ε ~ N(0, σ²ε I)`, into a Gaussian law, for `σ²ε > 0`, with mean
`D⁻¹ᐟ² B D¹ᐟ² β` and covariance `σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²`, including singular LD matrices.
The observed centered phenotype supplies the marginal estimates used in the reference
reconstruction `d̂_j = 1/(se_j² + b_j²/n_j)`. The reconstruction is a modeling approximation,
not an exact identity for arbitrary standard errors. The standardized-genotype rule
`d̂_j = n_j` is a separate reference construction.

The hierarchy hypotheses specify scaled inverse-chi-square variance marginals and,
conditional on the effect variance and fixed mixture weights `π c ≥ 0` summing to `1` with
variance multipliers `γ c ≥ 0`, independent BayesR marker effects. The first component is a
point mass at zero; the default grid is `(0, 0.01, 0.1, 1)`. The reference LD matrix `B̂` is
positive semidefinite with unit diagonal. For the exact and both reference likelihoods, for
almost every `b` under the prior predictive, the joint posterior is normalized likelihood times
prior, its effect marginal is the target `p(β | b, D, B)`, and full-conditional Gibbs updates of
markers and both variances preserve that target and retain the other coordinates.
This asserts the Gibbs target and update rule, without a convergence or mixing-rate claim.
At each state the genetic variance is the sample variance of `Xβ`, with divisor `n - 1`,
and SNP heritability is its share of genetic plus residual variance.

Positive real degrees of freedom and scales specify proper variance priors. The diagonal
reconstruction has positive denominators and marker sample sizes, as required for its
inverses. Centering is imposed on the observed phenotype, not on every realization of the
working Gaussian sampling model. The existing `ldMatrix X = XᵀX/n` is normalized explicitly;
it equals the correlation matrix directly for standardized columns.

Source: L. R. Lloyd-Jones, J. Zeng, J. Sidorenko et al., "Improved polygenic prediction by
Bayesian multiple regression on summary statistics", Nature Communications (2019), Methods,
"SBayesR model overview", Equations 1–10, and "Reference LD matrix construction",
https://doi.org/10.1038/s41467-019-12653-0. -/
public theorem_wanted summary_likelihood_bayesr
    (n p C : ℕ) (hn : 0 < n) (hp : 0 < p) (hC : 0 < C)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ j, ∑ i, X i j = 0) (hD : ∀ j, 0 < (Xᵀ * X) j j)
    (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    (se : Fin p → ℝ) (ns : Fin p → ℕ) (hns : ∀ j, 0 < ns j)
    (hrec : ∀ j, 0 < se j ^ 2 + GenomicPrediction.marginalEstimate X y j ^ 2 / ns j)
    (Bhat : Matrix (Fin p) (Fin p) ℝ) (hBhat : Bhat.PosSemidef)
    (hBhat_diag : ∀ j, Bhat j j = 1)
    (π γ : Fin C → ℝ) (hπ : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    (hγ : ∀ c, 0 ≤ γ c) (hγ_zero : γ ⟨0, hC⟩ = 0)
    (νβ sβ νε sε : ℝ) (hνβ : 0 < νβ) (hsβ : 0 < sβ)
    (hνε : 0 < νε) (hsε : 0 < sε)
    (μ : Measure (State p)) [IsProbabilityMeasure μ]
    (hβscale : μ.map (fun θ => θ.2.1) = scaledInvChiSquare νβ sβ)
    (hεscale : μ.map (fun θ => θ.2.2) = scaledInvChiSquare νε sε)
    (hprior : ∀ᵐ v ∂μ.map (fun θ => θ.2.1),
      (μ.map (fun θ => (θ.2.1, θ.1))).condKernel v =
        Measure.pi (fun _ : Fin p => markerPrior π γ v))
    (κ : Kernel (State p) (EuclideanSpace ℝ (Fin p))) [IsMarkovKernel κ]
    (hsampling : ∀ θ, κ θ =
      (multivariateGaussian 0 ((max θ.2.2 0) • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun ε => toLp 2 (GenomicPrediction.marginalEstimate X (X *ᵥ θ.1 + ofLp ε)))) :
    let d := fun j => (Xᵀ * X) j j
    let S := halfDiag d
    let R := invHalfDiag d
    let B := (n : ℝ) • (R * PolygenicRiskScore.ldMatrix X * R)
    let dhat := fun j => 1 / (se j ^ 2 + GenomicPrediction.marginalEstimate X y j ^ 2 / ns j)
    B = R * (Xᵀ * X) * R ∧ B.PosSemidef ∧
    GenomicPrediction.marginalEstimate X y = (GenomicPrediction.gramDiag X)⁻¹ *ᵥ (Xᵀ *ᵥ y) ∧
    (∀ (β : Fin p → ℝ) (ε : Fin n → ℝ),
      GenomicPrediction.marginalEstimate X (X *ᵥ β + ε) =
        (R * B * S) *ᵥ β + ((GenomicPrediction.gramDiag X)⁻¹ * Xᵀ) *ᵥ ε) ∧
    (∀ θ : State p, 0 < θ.2.2 →
      κ θ = multivariateGaussian (toEuclideanLin (R * B * S) (toLp 2 θ.1))
        (θ.2.2 • (R * B * R))) ∧
    (LDScore.IsStandardized X →
      GenomicPrediction.gramDiag X = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      B = PolygenicRiskScore.ldMatrix X) ∧
    (∀ j, 0 < dhat j) ∧
    (∀ θ : State p, 0 < θ.2.2 →
      referenceLikelihood dhat Bhat θ =
        multivariateGaussian
          (toEuclideanLin (invHalfDiag dhat * Bhat * halfDiag dhat) (toLp 2 θ.1))
          (θ.2.2 • (invHalfDiag dhat * Bhat * invHalfDiag dhat)) ∧
      referenceLikelihood (fun j => (ns j : ℝ)) Bhat θ =
        multivariateGaussian
          (toEuclideanLin (invHalfDiag (fun j => (ns j : ℝ)) * Bhat *
            halfDiag (fun j => (ns j : ℝ))) (toLp 2 θ.1))
          (θ.2.2 • (invHalfDiag (fun j => (ns j : ℝ)) * Bhat *
            invHalfDiag (fun j => (ns j : ℝ))))) ∧
    (∀ v : ℝ, 0 < v →
      IsProbabilityMeasure (markerPrior π γ v) ∧
      (gaussianReal 0 (Real.toNNReal (γ ⟨0, hC⟩ * v)) = Measure.dirac 0) ∧
      iIndepFun (fun j (β : Fin p → ℝ) => β j)
        (Measure.pi (fun _ : Fin p => markerPrior π γ v)) ∧
      ∀ j : Fin p,
        (Measure.pi (fun _ : Fin p => markerPrior π γ v)).map (fun β => β j) =
          markerPrior π γ v) ∧
    (∀ (w : Fin 4 → ℝ) (v : ℝ),
      markerPrior w ![0, 1 / 100, 1 / 10, 1] v =
        ENNReal.ofReal (w 0) • Measure.dirac 0 +
        ENNReal.ofReal (w 1) • gaussianReal 0 (Real.toNNReal (v / 100)) +
        ENNReal.ofReal (w 2) • gaussianReal 0 (Real.toNNReal (v / 10)) +
        ENNReal.ofReal (w 3) • gaussianReal 0 (Real.toNNReal v)) ∧
    (∀ q ∈ [(νβ, sβ), (νε, sε)],
      IsProbabilityMeasure (scaledInvChiSquare q.1 q.2) ∧
      (gammaMeasure (q.1 / 2) (1 / 2)).map (fun x => q.1 * q.2 / x) =
        scaledInvChiSquare q.1 q.2) ∧
    inferenceSpec μ κ ∧ inferenceSpec μ (referenceLikelihood dhat Bhat) ∧
    inferenceSpec μ (referenceLikelihood (fun j => (ns j : ℝ)) Bhat) ∧
    (∀ θ : State p, 0 < θ.2.2 →
      let vg := (θ.1 ⬝ᵥ (Xᵀ * X) *ᵥ θ.1) / ((n : ℝ) - 1)
      sampleVarUnbiased (X *ᵥ θ.1) = vg ∧
      snpHeritability X θ = vg / (vg + θ.2.2) ∧
      0 ≤ snpHeritability X θ ∧ snpHeritability X θ < 1)

end WantedExt.Biology.SBayesRWanted
