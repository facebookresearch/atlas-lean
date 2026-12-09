/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
public import MathlibExt.InformationTheory.ConditionalEntropy
import Mathlib.Tactic

/-!
# The information-theoretic decoupling lemma

Let `(X, Y)` be a pair of random variables with values in `𝒳 × 𝒴`, joint law `μ` and marginals
`μ_X`, `μ_Y`, and let `(X̄, Ȳ)` have law `μ_X ⊗ μ_Y`, the independent copy with the same marginals.
Their mutual information is the relative entropy `I(X; Y) = KL(μ ‖ μ_X ⊗ μ_Y) ∈ [0, ∞]`. If
`f(X̄, Ȳ)` is `σ`-sub-Gaussian and `I(X; Y) < ∞`, then `f(X, Y)` is integrable and the expectations
of `f` under the joint law and under the product of the marginals differ by at most
`√(2 σ² I(X; Y))`.

## Main results

* `abs_integral_sub_integral_prod_le_sqrt`: the decoupling lemma, with the mutual information in
  nats.
* `abs_integral_sub_integral_prod_le_sqrt_measureMutualInformation`: the same bound with the
  mutual information in bits, `√(2 σ² ln 2 · I_bits(X; Y))`.

Both are the case `ν = μ_X ⊗ μ_Y` of
`MathlibExt.InformationTheory.DonskerVaradhanSubgaussian.abs_integral_sub_integral_le_sqrt`.

## References

* A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning
  algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Section 3.1,
  Lemma 1 (p. 3); its proof is Appendix A (p. 11) of arXiv:1705.07809v2, the version read, whose
  numbering the proceedings share.
* D. Russo and J. Zou, *How much does your data exploration overfit? Controlling bias via
  information usage*, IEEE Transactions on Information Theory 66(1) (2020), 302–323;
  Proposition 1 (p. 3) of arXiv:1511.05219v3, the version read, is the case of a statistic chosen
  by a random index from a finite family.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

namespace MathlibExt.InformationTheory.MutualInformationDecoupling

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Information-theoretic decoupling lemma.** Let `μ` be a probability measure on `𝒳 × 𝒴`, the
joint law of a pair `(X, Y)`, with marginals `μ_X` and `μ_Y`, so that the product `μ_X ⊗ μ_Y` is
the law of an independent copy `(X̄, Ȳ)` with the same marginals, and let
`I(X; Y) = KL(μ ‖ μ_X ⊗ μ_Y) ∈ [0, ∞]` be their mutual information, in nats. Let
`f : 𝒳 × 𝒴 → ℝ` be measurable and let `σ ≥ 0` be such that `f(X̄, Ȳ)` is `σ`-sub-Gaussian: for
every real `λ`, the expectation `E[exp(λ (f(X̄, Ȳ) - E[f(X̄, Ȳ)]))]` is finite and its logarithm is
at most `λ² σ² / 2`. If `I(X; Y) < ∞`, then `f(X, Y)` is integrable and
`|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(2 σ² I(X; Y))`.

Source: A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of
learning algorithms*, NeurIPS 30 (2017), Section 3.1, Lemma 1 (p. 3), with its proof in Appendix A
(p. 11) of arXiv:1705.07809v2, the version read. Derived here: the integrability of `f(X, Y)`. -/
theorem abs_integral_sub_integral_prod_le_sqrt (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    (hI : klDiv μ (μ.fst.prod μ.snd) ≠ ⊤) {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) {σ : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun p => f p - ∫ q, f q ∂(μ.fst.prod μ.snd)) (σ ^ 2)
      (μ.fst.prod μ.snd)) :
    Integrable f μ ∧ |∫ p, f p ∂μ - ∫ p, f p ∂(μ.fst.prod μ.snd)| ≤
      √(2 * σ ^ 2 * (klDiv μ (μ.fst.prod μ.snd)).toReal) := by
  have h := DonskerVaradhanSubgaussian.abs_integral_sub_integral_le_sqrt hI hf hsub
  push_cast at h
  exact h

/-- **Information-theoretic decoupling lemma, in bits.** Let `μ` be a probability measure on
`𝒳 × 𝒴`, the joint law of a pair `(X, Y)`, with marginals `μ_X` and `μ_Y`, so that the product
`μ_X ⊗ μ_Y` is the law of an independent copy `(X̄, Ȳ)` with the same marginals, and let
`I_bits(X; Y) = KL(μ ‖ μ_X ⊗ μ_Y) / ln 2 ∈ [0, ∞]` be their mutual information in bits. Let
`f : 𝒳 × 𝒴 → ℝ` be measurable and let `σ ≥ 0` be such that `f(X̄, Ȳ)` is `σ`-sub-Gaussian: for
every real `λ`, the expectation `E[exp(λ (f(X̄, Ȳ) - E[f(X̄, Ȳ)]))]` is finite and its logarithm is
at most `λ² σ² / 2`. If `I_bits(X; Y) < ∞`, then `f(X, Y)` is integrable and
`|E[f(X, Y)] - E[f(X̄, Ȳ)]| ≤ √(2 σ² ln 2 · I_bits(X; Y))`.

Source: A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of
learning algorithms*, NeurIPS 30 (2017), Section 3.1, Lemma 1 (p. 3), with its proof in Appendix A
(p. 11) of arXiv:1705.07809v2, the version read, which is stated there with the mutual information
in nats. Derived here: the form in bits, and the integrability of `f(X, Y)`. -/
theorem abs_integral_sub_integral_prod_le_sqrt_measureMutualInformation
    (μ : ProbabilityMeasure (𝒳 × 𝒴)) (hI : measureMutualInformation μ ≠ ⊤) {f : 𝒳 × 𝒴 → ℝ}
    (hf : Measurable f) {σ : ℝ≥0}
    (hsub : HasSubgaussianMGF
      (fun p => f p - ∫ q, f q ∂((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd))
      (σ ^ 2) ((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd)) :
    Integrable f μ ∧
      |∫ p, f p ∂(μ : Measure (𝒳 × 𝒴)) -
          ∫ p, f p ∂((μ : Measure (𝒳 × 𝒴)).fst.prod (μ : Measure (𝒳 × 𝒴)).snd)| ≤
        √(2 * σ ^ 2 * log 2 * (measureMutualInformation μ).toReal) := by
  have hlog2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hc0 : ENNReal.ofReal (log 2) ≠ 0 := by simpa using hlog2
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
  have h := abs_integral_sub_integral_prod_le_sqrt (μ : Measure (𝒳 × 𝒴)) hKL hf hsub
  rw [hreal, ← mul_assoc] at h
  exact h

end MathlibExt.InformationTheory.MutualInformationDecoupling
