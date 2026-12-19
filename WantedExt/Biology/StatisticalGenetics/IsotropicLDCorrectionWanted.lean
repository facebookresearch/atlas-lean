/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LDCorrection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The LD trace relation for isotropic joint-fit effects

In the model of `WantedExt.Biology.LDCorrectionWanted.ld_corrected_cross_population_correlation`,
the joint-fit effects at genotyped SNPs are `gₖ = S_GG,k⁻¹ S_GA,k bₖ`. When `g₁` and `g₂` have
isotropic second moments, the genetic correlation `ρ_g` at genotyped SNPs and the correlation
`ρ_b` of causal effects satisfy `ρ_g τ(S_GG,1, S_GG,2) = ρ_b τ(S_GA,1, S_GA,2)`, with `τ` the
normalized Frobenius product of the LD blocks.

## References

* K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., *Estimating cross-population genetic
  correlations of causal effect sizes*, Genetic Epidemiology 43 (2019), 180–188, Materials and
  Methods, "Estimating ρ_g/ρ_b".
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.IsotropicLDCorrectionWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.LDCorrectionWanted

/-- **LD trace relation for isotropic joint-fit effects.** Let `G` embed `M_G` genotyped SNPs
among `M` SNPs, let `S₁, S₂` be the SNP covariance matrices of two populations with invertible
genotyped blocks `S_GG,k = Sₖ.submatrix G G`, and write `S_GA,k = Sₖ.submatrix G id`. Let the
causal effects `b₁, b₂` be centered Gaussian vectors with second moments `σₖ² I` (`σₖ > 0`) and
cross second moment `ρ_b σ₁ σ₂ I`, and let `gₖ = (regressionMap G Sₖ).mulVec bₖ`, that is
`S_GG,k⁻¹ S_GA,k bₖ`, be the joint-fit effects at the genotyped SNPs, with nonzero regression
maps; these are the hypotheses of `ld_corrected_cross_population_correlation`. Assume moreover
that `g₁` and `g₂` have isotropic second moments: `E[gₖ gₖᵀ] = σ_g,k² I` with `σ_g,k > 0`, and
`E[g₁ g₂ᵀ] = c I` for a real `c`. Then the genetic correlation `ρ_g` of `g₁` and `g₂`
(`geneticCorrelation`) satisfies `ρ_g τ(S_GG,1, S_GG,2) = ρ_b τ(S_GA,1, S_GA,2)`, where
`τ(A, B) = tr(A Bᵀ) / √(tr(A Aᵀ) tr(B Bᵀ))` (`tau`).

Source: K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic
correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188,
https://doi.org/10.1002/gepi.22173, PMCID PMC6375794, Materials and Methods, "Genotype-phenotype
model" (the joint-fit effects) and "Estimating ρ_g/ρ_b" (the display after "Combining the above
equations"). The source does not state the isotropy hypotheses; its step "It similarly follows
that" uses them. -/
theorem_wanted isotropic_ld_trace_relation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M M_G : ℕ) (G : Fin M_G ↪ Fin M)
    (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ)
    (hInv₁ : IsUnit (S₁.submatrix G G).det)
    (hInv₂ : IsUnit (S₂.submatrix G G).det)
    (b₁ b₂ : Ω → Fin M → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMean₁ : ∀ i, ∫ ω, b₁ ω i ∂μ = 0)
    (hMean₂ : ∀ i, ∫ ω, b₂ ω i ∂μ = 0)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ =
      if i = j then ρ_b * σ₁ * σ₂ else 0)
    (hMap₁ : regressionMap G S₁ ≠ 0) (hMap₂ : regressionMap G S₂ ≠ 0)
    (σg₁ σg₂ c : ℝ) (hσg₁ : 0 < σg₁) (hσg₂ : 0 < σg₂)
    (hIso₁ : ∀ a a', ∫ ω, (regressionMap G S₁).mulVec (b₁ ω) a *
        (regressionMap G S₁).mulVec (b₁ ω) a' ∂μ = if a = a' then σg₁ ^ 2 else 0)
    (hIso₂ : ∀ a a', ∫ ω, (regressionMap G S₂).mulVec (b₂ ω) a *
        (regressionMap G S₂).mulVec (b₂ ω) a' ∂μ = if a = a' then σg₂ ^ 2 else 0)
    (hIsoCross : ∀ a a', ∫ ω, (regressionMap G S₁).mulVec (b₁ ω) a *
        (regressionMap G S₂).mulVec (b₂ ω) a' ∂μ = if a = a' then c else 0) :
    geneticCorrelation μ (fun ω => (regressionMap G S₁).mulVec (b₁ ω))
        (fun ω => (regressionMap G S₂).mulVec (b₂ ω)) *
        tau (S₁.submatrix G G) (S₂.submatrix G G) =
      ρ_b * tau (S₁.submatrix G id) (S₂.submatrix G id)

end WantedExt.Biology.StatisticalGenetics.IsotropicLDCorrectionWanted
