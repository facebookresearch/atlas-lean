/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.LikelihoodMendelianRandomizationWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- Covariance block with standard errors `s`, `t` and variant correlation matrix `ρ`. -/
def associationCovariance {K : ℕ} (s t : Fin K → ℝ) (ρ : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  fun i j => s i * t j * ρ i j

/-- Concatenate exposure and outcome coordinates in that order. -/
def jointValues {K : ℕ} (x y : Fin K → ℝ) : EuclideanSpace ℝ (Fin K ⊕ Fin K) :=
  WithLp.toLp 2 (Sum.elim x y)

/-- The mean vector with nuisance exposure associations `ξ` and causal coefficient `β`. -/
def jointMean {K : ℕ} (ξ : Fin K → ℝ) (β : ℝ) : EuclideanSpace ℝ (Fin K ⊕ Fin K) :=
  jointValues ξ (fun k => β * ξ k)

/-- Joint covariance, including the transposed reverse cross-covariance block. -/
def jointCovariance {K : ℕ} (σX σY : Fin K → ℝ)
    (ρ : Matrix (Fin K) (Fin K) ℝ) (θ : ℝ) :
    Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
  Matrix.fromBlocks (associationCovariance σX σX ρ)
    (θ • associationCovariance σX σY ρ)
    ((θ • associationCovariance σX σY ρ).transpose)
    (associationCovariance σY σY ρ)

/-- The overlapping-sample Gaussian model; `θ = 0` gives non-overlapping samples. -/
noncomputable def summaryDataLaw {K : ℕ} (σX σY : Fin K → ℝ)
    (ρ : Matrix (Fin K) (Fin K) ℝ) (θ β : ℝ) (ξ : Fin K → ℝ) :
    Measure (EuclideanSpace ℝ (Fin K ⊕ Fin K)) :=
  multivariateGaussian (jointMean ξ β) (jointCovariance σX σY ρ θ)

/-- Normalized Gaussian log-density, meaningful for positive definite `S`. -/
noncomputable def gaussianLogDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m z : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ℝ :=
  -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) - Real.log S.det / 2 -
    (∑ i, ∑ j, (z i - m i) * S⁻¹ i j * (z j - m j)) / 2

/-- Likelihood of the published associations, with `ξ` retained as nuisance parameters. -/
noncomputable def summaryDataLikelihood {K : ℕ} (σX σY : Fin K → ℝ)
    (ρ : Matrix (Fin K) (Fin K) ℝ) (θ : ℝ) (x y : Fin K → ℝ)
    (β : ℝ) (ξ : Fin K → ℝ) : ℝ :=
  Real.exp (gaussianLogDensity (jointMean ξ β) (jointValues x y)
    (jointCovariance σX σY ρ θ))

/-- A likelihood estimate maximizes jointly over the causal coefficient and nuisance vector.
This predicate does not assert that a finite maximizer always exists. -/
def IsLikelihoodEstimate {K : ℕ} (σX σY : Fin K → ℝ)
    (ρ : Matrix (Fin K) (Fin K) ℝ) (θ : ℝ) (x y : Fin K → ℝ) (β : ℝ) : Prop :=
  ∃ ξ : Fin K → ℝ, ∀ (b : ℝ) (η : Fin K → ℝ),
    summaryDataLikelihood σX σY ρ θ x y b η ≤
      summaryDataLikelihood σX σY ρ θ x y β ξ

/-- Log-likelihood for independent outcome estimates when exposure associations are exact.
For positive `σY`, this includes the Gaussian normalization constants. -/
noncomputable def exactExposureLogLikelihood {K : ℕ} (x y σY : Fin K → ℝ) (β : ℝ) : ℝ :=
  -((K : ℝ) / 2) * Real.log (2 * Real.pi) - (∑ k, Real.log (σY k)) -
    weightedSSR x y σY β / 2

/-- The weighted-residual minimization theorem gives the corresponding log-likelihood bound. -/
theorem exactExposureLogLikelihood_le_ivw {K : ℕ} (x y σY : Fin K → ℝ) (β : ℝ) :
    exactExposureLogLikelihood x y σY β ≤ exactExposureLogLikelihood x y σY (ivw x y σY) := by
  have h := ivw_le_weightedSSR x y σY β
  unfold exactExposureLogLikelihood
  linarith

/-- **Likelihood-based summary-data Mendelian randomization.** The joint model has mean
`(ξ, β ξ)` and covariance blocks `ΣX`, `ΣY`, `ΣXY` and `ΣXYᵀ`, where
`ΣXᵢⱼ = σXᵢ σXⱼ ρᵢⱼ`, `ΣYᵢⱼ = σYᵢ σYⱼ ρᵢⱼ` and
`ΣXYᵢⱼ = θ σXᵢ σYⱼ ρᵢⱼ`. Its marginals are multivariate normal, and each coordinate has
the stated scalar normal law. At `θ = 0` the two vectors are independent; if also `ρ = 1`,
all `2K` scalar estimates are independent. The covariance blocks agree with their specified
entries, including the transpose for the reverse cross-covariance.

A finite, nonempty variant set, positive standard errors, a positive semidefinite correlation
matrix with unit diagonal, and `|θ| ≤ 1` ensure a valid covariance. For a density-based likelihood,
`ρ` positive definite and `|θ| < 1` ensure nondegeneracy. `IsLikelihoodEstimate` specifies joint
maximization over `β` and `ξ`; the same likelihood can be combined with a prior for Bayesian
inference, without choosing a prior here. No universal existence of a finite MLE is asserted.

For independent outcomes with the exposure associations treated as exact (`ξ = x`), the
likelihood is uniquely maximized at the existing IVW estimator when some `xₖ ≠ 0`. This is the
exact-exposure model, rather than an assertion of convergence as the exposure errors tend to zero.

Source: S. Burgess, R. A. Scott, N. J. Timpson, G. Davey Smith, S. G. Thompson and the
EPIC-InterAct Consortium, "Using published data in Mendelian randomization: a blueprint for
efficient identification of causal risk factors", European Journal of Epidemiology 30 (2015),
543–552, equations (1)–(5), https://doi.org/10.1007/s10654-015-0011-z. -/
public theorem_wanted likelihood_summaryData {K : ℕ} (hK : 0 < K)
    (σX σY : Fin K → ℝ) (ρ : Matrix (Fin K) (Fin K) ℝ) (θ β : ℝ) (ξ : Fin K → ℝ)
    (hσX : ∀ k, 0 < σX k) (hσY : ∀ k, 0 < σY k)
    (hρ : ρ.PosSemidef) (hdiag : ∀ k, ρ k k = 1) (hθ : |θ| ≤ 1) :
    let μ := summaryDataLaw σX σY ρ θ β ξ
    let X := fun z : EuclideanSpace ℝ (Fin K ⊕ Fin K) =>
      WithLp.toLp 2 (fun k : Fin K => z (Sum.inl k))
    let Y := fun z : EuclideanSpace ℝ (Fin K ⊕ Fin K) =>
      WithLp.toLp 2 (fun k : Fin K => z (Sum.inr k))
    (jointCovariance σX σY ρ θ).PosSemidef ∧
    HasLaw X (multivariateGaussian (WithLp.toLp 2 ξ) (associationCovariance σX σX ρ)) μ ∧
    HasLaw Y (multivariateGaussian (WithLp.toLp 2 (fun k => β * ξ k))
      (associationCovariance σY σY ρ)) μ ∧
    (∀ k, HasLaw (fun z => z (Sum.inl k)) (gaussianReal (ξ k) ((σX k) ^ 2).toNNReal) μ ∧
      HasLaw (fun z => z (Sum.inr k)) (gaussianReal (β * ξ k) ((σY k) ^ 2).toNNReal) μ) ∧
    (∀ i j,
      cov[fun z => z (Sum.inl i), fun z => z (Sum.inl j); μ] = σX i * σX j * ρ i j ∧
      cov[fun z => z (Sum.inr i), fun z => z (Sum.inr j); μ] = σY i * σY j * ρ i j ∧
      cov[fun z => z (Sum.inl i), fun z => z (Sum.inr j); μ] = θ * σX i * σY j * ρ i j ∧
      cov[fun z => z (Sum.inr i), fun z => z (Sum.inl j); μ] = θ * σX j * σY i * ρ j i) ∧
    (θ = 0 → IndepFun X Y μ) ∧
    (θ = 0 → ρ = 1 → iIndepFun (fun k z => z k) μ) ∧
    (ρ.PosDef → |θ| < 1 →
      (jointCovariance σX σY ρ θ).PosDef ∧
      μ = volume.withDensity (fun z => ENNReal.ofReal
        (Real.exp (gaussianLogDensity (jointMean ξ β) z (jointCovariance σX σY ρ θ))))) ∧
    (∀ (x y : Fin K → ℝ), (∃ k, x k ≠ 0) →
      (∀ b, Real.log (∏ k, gaussianPDFReal (b * x k) ((σY k) ^ 2).toNNReal (y k)) =
        exactExposureLogLikelihood x y σY b) ∧
      (∀ b, exactExposureLogLikelihood x y σY b ≤
        exactExposureLogLikelihood x y σY (ivw x y σY)) ∧
      (∀ b, (∀ c, exactExposureLogLikelihood x y σY c ≤
        exactExposureLogLikelihood x y σY b) ↔ b = ivw x y σY) ∧
      ivw x y σY = (∑ k, x k * y k / (σY k) ^ 2) / (∑ k, (x k) ^ 2 / (σY k) ^ 2))

end WantedExt.Biology.LikelihoodMendelianRandomizationWanted
