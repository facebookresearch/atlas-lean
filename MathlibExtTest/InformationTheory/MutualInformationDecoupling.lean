/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformationDecoupling
import Mathlib.Tactic

/-!
# Tests for the information-theoretic decoupling lemma

* For a function with values in `[0, 1]`, Hoeffding's lemma makes it `1/2`-sub-Gaussian, and the
  decoupling lemma reads `|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(I(X; Y) / 2)`, the bounded case that
  Xu and Raginsky note after their Theorem 1.
* The same bound with the mutual information in bits reads
  `|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(ln 2 · I_bits(X; Y) / 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.MutualInformationDecoupling

namespace MathlibExtTest.InformationTheory.MutualInformationDecoupling

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- For a measurable `f` with values in `[0, 1]`,
`|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(I(X; Y) / 2)`, the mutual information in nats. -/
theorem abs_integral_sub_integral_prod_le_sqrt_half (μ : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure μ] (hI : klDiv μ (μ.fst.prod μ.snd) ≠ ⊤) {f : 𝒳 × 𝒴 → ℝ}
    (hf : Measurable f) (h01 : ∀ p, f p ∈ Set.Icc 0 1) :
    |∫ p, f p ∂μ - ∫ p, f p ∂(μ.fst.prod μ.snd)| ≤
      √((klDiv μ (μ.fst.prod μ.snd)).toReal / 2) := by
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ.fst.prod μ.snd) hf.aemeasurable
    (Filter.Eventually.of_forall h01)
  have hσ : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 2 : ℝ≥0) ^ 2 := by
    simp
  rw [hσ] at hsub
  have h := (abs_integral_sub_integral_prod_le_sqrt μ hI hf hsub).2
  convert h using 2
  push_cast
  ring

/-- In bits: for a measurable `f` with values in `[0, 1]`,
`|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(ln 2 · I_bits(X; Y) / 2)`. -/
theorem abs_integral_sub_integral_prod_le_sqrt_half_bits (μ : ProbabilityMeasure (𝒳 × 𝒴))
    (hI : measureMutualInformation μ ≠ ⊤) {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f)
    (h01 : ∀ p, f p ∈ Set.Icc 0 1) :
    |∫ p, f p ∂(μ : Measure (𝒳 × 𝒴)) -
        ∫ p, f p ∂((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd)| ≤
      √(log 2 * (measureMutualInformation μ).toReal / 2) := by
  have hsub := hasSubgaussianMGF_of_mem_Icc
    (μ := (μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd) hf.aemeasurable
    (Filter.Eventually.of_forall h01)
  have hσ : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 2 : ℝ≥0) ^ 2 := by
    simp
  rw [hσ] at hsub
  have h := (abs_integral_sub_integral_prod_le_sqrt_measureMutualInformation μ hI hf hsub).2
  convert h using 2
  push_cast
  ring

end MathlibExtTest.InformationTheory.MutualInformationDecoupling
