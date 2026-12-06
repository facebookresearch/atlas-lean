/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Domains.Biology.StatisticalGenetics.MixedModel

@[expose] public section

namespace WantedExt.Biology.RegionalMarginalSamplingWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics

/-- The regional marginal estimates `Xᵀ (X b + e) / N`, with individuals as rows
and markers as columns, using the existing normalized marginal-effect estimator. -/
noncomputable def marginalEstimates {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (e : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j => MixedModel.marginalEffect X b.ofLp (fun i z => z i) j e)

/-- **Sampling moments of regional marginal effect estimates**: for fixed standardized
regional genotypes, `Y = X β + ε` and residuals with conditional mean zero and conditional
covariance `(1 - h2) I`, the marginal estimates `Xᵀ Y / N` have conditional mean `D β` and
covariance `((1 - h2) / N) D`, where `D = Xᵀ X / N`. If `D` is invertible, the joint estimates
`D⁻¹ β̃` are conditionally unbiased with covariance `((1 - h2) / N) D⁻¹`.

The finite sample has `N > 0`. Measurability and square integrability under almost every
conditional residual law make the stated finite conditional moments well-defined; no
integrability or distributional restriction on the effect prior is imposed. Conditioning
is expressed using regular conditional distributions, with equalities almost everywhere
under the law of `β`. The matrix orientation follows the repository convention.

The LDpred approximation `β̃ | β ≈ N(D β, D / N)` is a Gaussian modelling approximation:
conditional moments alone do not imply normality. The final clauses record its covariance
error, the exact Gaussian specialization when the conditional residual law is Gaussian,
and simulation of the surrogate by adding `N(0, D / N)` noise to `D β`, using only `D`.
Small regional heritability controls the covariance error, not a distance to a Gaussian law.

Source: B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., "Modeling Linkage
Disequilibrium Increases Accuracy of Polygenic Risk Scores", American Journal of Human
Genetics 97 (2015), 576–592, Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.001. -/
public theorem_wanted conditional_moments_joint_gaussian
    (N M : ℕ) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix (Fin N) (Fin M) ℝ) (hX : LDScore.IsStandardized X)
    (β : Ω → EuclideanSpace ℝ (Fin M)) (ε : Ω → EuclideanSpace ℝ (Fin N))
    (hβ : Measurable β) (hε : Measurable ε) (h2 : ℝ)
    (hεL2 : ∀ᵐ b ∂μ.map β, ∀ i,
      MemLp (fun e : EuclideanSpace ℝ (Fin N) => e i) 2 (condDistrib ε β μ b))
    (hmean : ∀ᵐ b ∂μ.map β, ∀ i,
      ∫ e : EuclideanSpace ℝ (Fin N), e i ∂condDistrib ε β μ b = 0)
    (hcov : ∀ᵐ b ∂μ.map β, ∀ i k,
      cov[fun e : EuclideanSpace ℝ (Fin N) => e i,
        fun e : EuclideanSpace ℝ (Fin N) => e k; condDistrib ε β μ b] =
          if i = k then 1 - h2 else 0) :
    let D : Matrix (Fin M) (Fin M) ℝ := LDScore.ldCorr X
    let βmarg := fun ω => marginalEstimates X (β ω) (ε ω)
    let βjoint := fun ω => toEuclideanLin D⁻¹ (βmarg ω)
    (∀ᵐ b ∂μ.map β, ∀ j,
      ∫ z : EuclideanSpace ℝ (Fin M), z j ∂condDistrib βmarg β μ b =
        (toEuclideanLin D b) j)
    ∧ (∀ᵐ b ∂μ.map β, ∀ j k,
      cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
        fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βmarg β μ b] =
          ((1 - h2) / (N : ℝ)) * D j k)
    ∧ (IsUnit D →
      (∀ᵐ b ∂μ.map β, ∀ j,
        ∫ z : EuclideanSpace ℝ (Fin M), z j ∂condDistrib βjoint β μ b = b j)
      ∧ (∀ᵐ b ∂μ.map β, ∀ j k,
        cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
          fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βjoint β μ b] =
            ((1 - h2) / (N : ℝ)) * D⁻¹ j k))
    ∧ (∀ᵐ b ∂μ.map β, ∀ j k,
      |cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
        fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βmarg β μ b] -
          D j k / (N : ℝ)| ≤ |h2| / (N : ℝ))
    ∧ ((∀ᵐ b ∂μ.map β,
        condDistrib ε β μ b = multivariateGaussian 0
          ((1 - h2) • (1 : Matrix (Fin N) (Fin N) ℝ))) →
      ∀ᵐ b ∂μ.map β, condDistrib βmarg β μ b =
        multivariateGaussian (toEuclideanLin D b) (((1 - h2) / (N : ℝ)) • D))
    ∧ (∀ b : EuclideanSpace ℝ (Fin M),
      (multivariateGaussian 0 ((1 / (N : ℝ)) • D)).map
          (fun z => toEuclideanLin D b + z) =
        multivariateGaussian (toEuclideanLin D b) ((1 / (N : ℝ)) • D))

end WantedExt.Biology.RegionalMarginalSamplingWanted
