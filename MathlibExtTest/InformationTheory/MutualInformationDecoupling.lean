/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformationDecoupling
public import MathlibExt.InformationTheory.ConditionalEntropy
import Mathlib.Tactic

/-!
# Tests for the information-theoretic decoupling lemma

* For a measurable function with values in `[0, 1]`, Hoeffding's lemma makes it `1/2`-sub-Gaussian
  (a function with values in `[a, b]` is `(b - a) / 2`-sub-Gaussian, as Xu and Raginsky recall after
  their Theorem 1), and the decoupling lemma reads `|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(I(X; Y) / 2)`.
* With the mutual information in bits, `I_bits(X; Y) = I(X; Y) / ln 2`, the decoupling lemma reads
  `|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(2 σ² ln 2 · I_bits(X; Y))`.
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

/-- The decoupling lemma with the mutual information in bits:
`|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(2 σ² ln 2 · I_bits(X; Y))`. -/
theorem abs_integral_sub_integral_prod_le_sqrt_bits (μ : ProbabilityMeasure (𝒳 × 𝒴))
    (hI : measureMutualInformation μ ≠ ⊤) {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) {σ : ℝ≥0}
    (hsub : HasSubgaussianMGF
      (fun p => f p - ∫ q, f q ∂((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd))
      (σ ^ 2) ((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd)) :
    |∫ p, f p ∂(μ : Measure (𝒳 × 𝒴)) -
        ∫ p, f p ∂((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd)| ≤
      √(2 * σ ^ 2 * log 2 * (measureMutualInformation μ).toReal) := by
  have hlog2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hcT : ENNReal.ofReal (log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMI : measureMutualInformation μ =
      klDiv (μ : Measure (𝒳 × 𝒴)) ((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd) /
        ENNReal.ofReal (log 2) := rfl
  have hKL : klDiv (μ : Measure (𝒳 × 𝒴))
      ((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd) ≠ ⊤ := by
    intro htop
    rw [hMI, htop, ENNReal.top_div_of_ne_top hcT] at hI
    exact hI rfl
  have hreal : (klDiv (μ : Measure (𝒳 × 𝒴))
      ((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd)).toReal =
      log 2 * (measureMutualInformation μ).toReal := by
    rw [hMI, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog2.le]
    field_simp
  have h := (abs_integral_sub_integral_prod_le_sqrt (μ : Measure (𝒳 × 𝒴)) hKL hf hsub).2
  rw [hreal, ← mul_assoc] at h
  exact h

end MathlibExtTest.InformationTheory.MutualInformationDecoupling
