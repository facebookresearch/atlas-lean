/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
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
  nats. It is the case `ν = μ_X ⊗ μ_Y` of
  `MathlibExt.InformationTheory.DonskerVaradhanSubgaussian.abs_integral_sub_integral_le_sqrt`.

With the mutual information in bits, `I_bits(X; Y) = I(X; Y) / ln 2`, the bound reads
`√(2 σ² ln 2 · I_bits(X; Y))`.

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

end MathlibExt.InformationTheory.MutualInformationDecoupling
