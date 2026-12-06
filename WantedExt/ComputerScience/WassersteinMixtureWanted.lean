/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

/-!
# Wasserstein cost of mixtures with common weights

Mixing two families of laws with the same weights costs at most the weighted average of
the `p`-th power Wasserstein costs, for `W_p` the Wasserstein distance of
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)

namespace MathlibExt.ComputerScience.WassersteinMixtureWanted

/-- **Wasserstein cost of mixtures with common weights.** Let `1 ≤ p`, let `I` be a finite
index set, let `w i ≥ 0` with `∑ i, w i = 1`, and let `ν i` and `μ i` be Borel probability
measures on `ℝ`. Then, in `[0, ∞]`,
`W_p^p(∑ i, w i • ν i, ∑ i, w i • μ i) ≤ ∑ i, w i * W_p^p(ν i, μ i)`, where the mixtures
are the stated weighted sums of measures and `0 * ∞ = 0` is `ℝ≥0∞` multiplication.

In particular, if events `A i` partition a probability space with `P(A i) > 0` and `U, V`
are real random variables, then
`W_p^p(Law U, Law V) ≤ ∑ i, P(A i) * W_p^p(Law(U | A i), Law(V | A i))`: the instance
`w := P(A ·)`, `ν := Law(U | ·)`, `μ := Law(V | ·)`, not stated separately.

Sources: C. Villani, *Optimal transport, old and new*, lecture notes for the 2005
Saint-Flour Probability Summer School, version of June 14, 2008, Chapter 4, Theorem 4.8
(convexity of the optimal cost) and its proof, p. 59, and Chapter 6, Definition 6.1,
p. 105; M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on
Reinforcement Learning*, ICML 2017 (arXiv:1707.06887v1,
https://arxiv.org/abs/1707.06887v1), Section 3.2, Lemma 1 (partition lemma) and its proof
in Appendix B, as historical context only: the stated lemma, about the laws of the
products `A i * U` and `A i * V`, fails for `p > 1`. -/
theorem_wanted wasserstein_mixture_le {I : Type*} [Fintype I] {p : ℝ} (hp : 1 ≤ p)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (ν μ : I → ProbabilityMeasure ℝ)
    (νmix μmix : ProbabilityMeasure ℝ)
    (hν : (νmix : Measure ℝ) = ∑ i, ENNReal.ofReal (w i) • (ν i : Measure ℝ))
    (hμ : (μmix : Measure ℝ) = ∑ i, ENNReal.ofReal (w i) • (μ i : Measure ℝ)) :
    (wasserstein p νmix μmix) ^ p ≤
      ∑ i, ENNReal.ofReal (w i) * (wasserstein p (ν i) (μ i)) ^ p

end MathlibExt.ComputerScience.WassersteinMixtureWanted
