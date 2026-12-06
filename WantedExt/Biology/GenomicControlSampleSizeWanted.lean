/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

@[expose] public section

namespace WantedExt.Biology.GenomicControlSampleSizeWanted

open MeasureTheory MathlibExt.Biology.StatisticalGenetics.LDScore
  MathlibExt.Biology.StatisticalGenetics.LDScoreInflation
  MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

/-- Stratification inflation scales linearly with sample size in the LD-score model.
For two probability models with positive individual and marker counts, standardized
genotypes, mean-zero effects and noise, shared SNP heritability `h2`, and the same
marker-independent stratification term `a`, equal normalized mean LD scores imply
`λ₂ - (1 - h2) = (N₂ / N₁) * (λ₁ - (1 - h2))`, where
`λₖ = lambdaGC Dₖ Xₖ sₖ cₖ`. In particular, when `h2 = 0`,
`λ₂ = (N₂ / N₁) * (λ₁ - 1) + 1`, without a condition on the LD scores.

The model assumptions and nonempty marker sets are those of
`mean_integral_chiSqStrat_of_const`, which gives
`λₖ = 1 - h2 + Nₖ * (h2 * (meanLDScore Xₖ / Mₖ) + a)`.
All ratios in the conclusions are real divisions.

Sources: A. A. Zaidi and I. Mathieson, "Demographic history mediates the effect of
stratification on polygenic scores", eLife 9 (2020), e61548, Materials and methods,
Equation 1 and the choice of migration rates, https://doi.org/10.7554/eLife.61548;
B. K. Bulik-Sullivan et al., "LD Score regression distinguishes confounding from
polygenicity in genome-wide association studies", Nature Genetics 47 (2015), 291–295,
Equation 1, https://doi.org/10.1038/ng.3211. -/
public theorem_wanted lambdaGC_sub_eq_div_mul_lambdaGC_sub
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {N₁ N₂ M₁ M₂ : ℕ} {h2 a : ℝ}
    (D₁ : Model μ₁ N₁ M₁) (X₁ : Matrix (Fin N₁) (Fin M₁) ℝ)
    (hN₁ : N₁ ≠ 0) (hM₁ : M₁ ≠ 0) (hX₁ : IsStandardized X₁)
    (hβ₁ : ∀ k, ∫ ω, D₁.beta k ω ∂μ₁ = 0)
    (hε₁ : ∀ i, ∫ ω, D₁.eps i ω ∂μ₁ = 0) (hh₁ : D₁.h2 = h2)
    (s₁ : ℝ) (c₁ : Fin N₁ → ℝ)
    (ha₁ : ∀ j, s₁ ^ 2 * ((∑ i, X₁ i j * c₁ i) / N₁) ^ 2 = a)
    (D₂ : Model μ₂ N₂ M₂) (X₂ : Matrix (Fin N₂) (Fin M₂) ℝ)
    (hN₂ : N₂ ≠ 0) (hM₂ : M₂ ≠ 0) (hX₂ : IsStandardized X₂)
    (hβ₂ : ∀ k, ∫ ω, D₂.beta k ω ∂μ₂ = 0)
    (hε₂ : ∀ i, ∫ ω, D₂.eps i ω ∂μ₂ = 0) (hh₂ : D₂.h2 = h2)
    (s₂ : ℝ) (c₂ : Fin N₂ → ℝ)
    (ha₂ : ∀ j, s₂ ^ 2 * ((∑ i, X₂ i j * c₂ i) / N₂) ^ 2 = a) :
    (meanLDScore X₁ / M₁ = meanLDScore X₂ / M₂ →
      lambdaGC D₂ X₂ s₂ c₂ - (1 - h2) =
        (N₂ : ℝ) / (N₁ : ℝ) * (lambdaGC D₁ X₁ s₁ c₁ - (1 - h2))) ∧
    (h2 = 0 → lambdaGC D₂ X₂ s₂ c₂ =
      (N₂ : ℝ) / (N₁ : ℝ) * (lambdaGC D₁ X₁ s₁ c₁ - 1) + 1)

end WantedExt.Biology.GenomicControlSampleSizeWanted
