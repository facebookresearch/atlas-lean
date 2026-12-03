/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

/-!
# Stratification inflation scales linearly with sample size

Consider the LD-score model with a fixed stratification shift (`LDScoreInflation.chiSqStrat`)
whose stratification term `a = s ^ 2 * ((∑ i, X i j * c i) / N) ^ 2` is the same for every
marker `j`. For a probability measure, mean-zero effects and noise, a standardized genotype
matrix and `N, M ≠ 0`, the population genomic-control factor `λ_GC` (`GenomicControl.lambdaGC`),
the mean `(∑ j, 𝔼[χ²_j]) / M` of the expected association statistics, is

  `λ_GC = 1 - h² + N * (h² * (ℓ̄ / M) + a)`,

where `ℓ̄` is the mean LD score (`LDScoreInflation.mean_integral_chiSqStrat_of_const`). So the
excess of `λ_GC` over the null level `1 - h²` is `N` times `h² * (ℓ̄ / M) + a`, which is built
from the quantities per individual `h²`, `ℓ̄ / M` and `a`.

## Main result

`lambdaGC_sub_eq_div_mul_lambdaGC_sub`: take two such models, at sample sizes `N₁, N₂ ≠ 0`, with
the same heritability `h²` and the same stratification term `a`.

* If they also have the same `ℓ̄ / M`, then
  `λ_GC(N₂) - (1 - h²) = (N₂ / N₁) * (λ_GC(N₁) - (1 - h²))`.
* If `h² = 0`, then `λ_GC(N₂) = (N₂ / N₁) * (λ_GC(N₁) - 1) + 1`, whatever the values of `ℓ̄ / M`.

## References

* A. A. Zaidi and I. Mathieson, *Demographic history mediates the effect of stratification on
  polygenic scores*, eLife 9 (2020), e61548. Materials and methods, "Simulations of population
  structure", Equation 1.
* B. K. Bulik-Sullivan, P.-R. Loh, H. K. Finucane, S. Ripke, J. Yang, Schizophrenia Working
  Group of the Psychiatric Genomics Consortium, N. Patterson, M. J. Daly, A. L. Price,
  B. M. Neale, *LD Score regression distinguishes confounding from polygenicity in
  genome-wide association studies*, Nat. Genet. 47 (2015), 291–295. Equation 1.
-/

public section

open MeasureTheory MathlibExt.Biology.StatisticalGenetics.LDScore
  MathlibExt.Biology.StatisticalGenetics.LDScoreInflation
  MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

namespace Domains.Biology.StatisticalGenetics.GenomicControlSampleSize

-- The excess of `λ_GC` over the null level `1 - h²` is `N * (h² * (ℓ̄ / M) + a)`.
private theorem lambdaGC_sub_eq_mul {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N M : ℕ} (D : Model μ N M) (X : Matrix (Fin N) (Fin M) ℝ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hX : IsStandardized X) (hβ : ∀ k, ∫ ω, D.beta k ω ∂μ = 0)
    (hε : ∀ i, ∫ ω, D.eps i ω ∂μ = 0) (s : ℝ) (c : Fin N → ℝ) {a : ℝ}
    (ha : ∀ j, s ^ 2 * ((∑ i, X i j * c i) / N) ^ 2 = a) :
    lambdaGC D X s c - (1 - D.h2) = N * (D.h2 * (meanLDScore X / M) + a) := by
  rw [lambdaGC, mean_integral_chiSqStrat_of_const D X hN hM hX hβ hε s c ha]
  ring

variable {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {N₁ N₂ M₁ M₂ : ℕ}

/-- **In the LD-score model, stratification inflation scales linearly with sample size.** For
`k = 1, 2`, let `Dₖ` be an LD-score model with `Nₖ ≠ 0` individuals and `Mₖ ≠ 0` markers on a
probability space, with mean-zero effects and noise and heritability `Dₖ.h2 = h2`; let `Xₖ` be a
standardized genotype matrix; and let the stratification shift `sₖ` along the axis `cₖ` have the
term `sₖ ^ 2 * ((∑ i, Xₖ i j * cₖ i) / Nₖ) ^ 2 = a` for every marker `j`, with the same `a` for
both models. Write `λₖ = lambdaGC Dₖ Xₖ sₖ cₖ` for the population genomic-control factor at
sample size `Nₖ`, and `ℓ̄ₖ = meanLDScore Xₖ` for the mean LD score. Then:

* if `ℓ̄₁ / M₁ = ℓ̄₂ / M₂`, then `λ₂ - (1 - h2) = (N₂ / N₁) * (λ₁ - (1 - h2))`;
* if `h2 = 0`, then `λ₂ = (N₂ / N₁) * (λ₁ - 1) + 1`, with no condition on `ℓ̄₁ / M₁` and
  `ℓ̄₂ / M₂`.

Both follow from `λₖ - (1 - h2) = Nₖ * (h2 * (ℓ̄ₖ / Mₖ) + a)`, a consequence of
`LDScoreInflation.mean_integral_chiSqStrat_of_const`: the excess of the factor over the null
level `1 - h2` is `Nₖ` times a quantity built from `h2`, `ℓ̄ₖ / Mₖ` and `a`. In the LD-score
equation `𝔼[χ²_j | ℓ_j] = N * h² * ℓ_j / M + N * a + 1` of Bulik-Sullivan et al. (2015,
Equation 1), the polygenic and the confounding terms are likewise both proportional to `N`.
Zaidi and Mathieson (2020, Materials and methods, Equation 1) rescale the genomic inflation of a
GWAS of birthplace coordinates from 300,000 to 9,000 individuals by
`λ_9k = (9 / 300) * (λ_300k - 1) + 1`, because genomic inflation scales linearly with sample
size. -/
theorem lambdaGC_sub_eq_div_mul_lambdaGC_sub [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {h2 a : ℝ}
    (D₁ : Model μ₁ N₁ M₁) (X₁ : Matrix (Fin N₁) (Fin M₁) ℝ) (hN₁ : N₁ ≠ 0) (hM₁ : M₁ ≠ 0)
    (hX₁ : IsStandardized X₁) (hβ₁ : ∀ k, ∫ ω, D₁.beta k ω ∂μ₁ = 0)
    (hε₁ : ∀ i, ∫ ω, D₁.eps i ω ∂μ₁ = 0) (hh₁ : D₁.h2 = h2) (s₁ : ℝ) (c₁ : Fin N₁ → ℝ)
    (ha₁ : ∀ j, s₁ ^ 2 * ((∑ i, X₁ i j * c₁ i) / N₁) ^ 2 = a)
    (D₂ : Model μ₂ N₂ M₂) (X₂ : Matrix (Fin N₂) (Fin M₂) ℝ) (hN₂ : N₂ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hX₂ : IsStandardized X₂) (hβ₂ : ∀ k, ∫ ω, D₂.beta k ω ∂μ₂ = 0)
    (hε₂ : ∀ i, ∫ ω, D₂.eps i ω ∂μ₂ = 0) (hh₂ : D₂.h2 = h2) (s₂ : ℝ) (c₂ : Fin N₂ → ℝ)
    (ha₂ : ∀ j, s₂ ^ 2 * ((∑ i, X₂ i j * c₂ i) / N₂) ^ 2 = a) :
    (meanLDScore X₁ / M₁ = meanLDScore X₂ / M₂ →
      lambdaGC D₂ X₂ s₂ c₂ - (1 - h2) = N₂ / N₁ * (lambdaGC D₁ X₁ s₁ c₁ - (1 - h2))) ∧
    (h2 = 0 → lambdaGC D₂ X₂ s₂ c₂ = N₂ / N₁ * (lambdaGC D₁ X₁ s₁ c₁ - 1) + 1) := by
  have e₁ := lambdaGC_sub_eq_mul D₁ X₁ hN₁ hM₁ hX₁ hβ₁ hε₁ s₁ c₁ ha₁
  have e₂ := lambdaGC_sub_eq_mul D₂ X₂ hN₂ hM₂ hX₂ hβ₂ hε₂ s₂ c₂ ha₂
  rw [hh₁] at e₁
  rw [hh₂] at e₂
  -- The identity holds as soon as the polygenic terms per individual agree.
  have key (hq : h2 * (meanLDScore X₁ / M₁) = h2 * (meanLDScore X₂ / M₂)) :
      lambdaGC D₂ X₂ s₂ c₂ - (1 - h2) = N₂ / N₁ * (lambdaGC D₁ X₁ s₁ c₁ - (1 - h2)) := by
    rw [e₂, e₁, hq, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN₁)]
  refine ⟨fun hℓ => key (by rw [hℓ]), fun h0 => ?_⟩
  have h := key (by simp [h0])
  rw [h0, sub_zero] at h
  linear_combination h

end Domains.Biology.StatisticalGenetics.GenomicControlSampleSize
