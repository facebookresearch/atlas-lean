/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FirstSuccessLaw
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Analysis.Complex.Exponential

/-!
# Repeated simulation attempts with independent success coins

Wanted total-variation bounds for the first-success output law and uniform challenge guessing.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.TotalVariationDistance

/-- **Repeated simulation attempts with independent success coins.** On a measurable output
space, let `μ` be a probability law and let `a` be the probability law of one attempt, with
`Sum.inl ()` representing failure and `Sum.inr x` success with output `x`. For `p ∈ [0,1]`,
assume the successful-output submeasure is `p • μ`. When `p > 0`, this says that success has
probability `p` and the output conditioned on success has law `μ`; for `p = 0` it avoids
conditioning on a null event.

The fresh independent draws in `firstSuccessLaw a d k` return the first successful output,
or the fixed fallback `d` if all `k` attempts fail, including when `k = 0`. Their total
variation distance to `μ` is at most `(1 - p)^k`. In particular, guessing uniformly from
`m > 0` challenges gives `p = 1/m`, and `n * m` attempts have distance at most `exp (-n)`
from the honest view, provided successful attempts have that view's law.

Source: ATLAS, *Repeated simulation attempts with independent success coins*;
O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University
Press (2001); S. Goldwasser, S. Micali and C. Rackoff, *The Knowledge Complexity of
Interactive Proof Systems*, SIAM Journal on Computing 18(1) (1989). -/
theorem_wanted totalVariationDist_repeatedSimulation_le {Ω : Type*} [MeasurableSpace Ω]
    (a : Measure (Unit ⊕ Ω)) [IsProbabilityMeasure a]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : p ∈ Set.Icc 0 1) (d : Ω)
    (hsuccess : a.comap Sum.inr = ENNReal.ofReal p • μ) :
    (∀ k : ℕ, totalVariationDist (firstSuccessLaw a d k) μ ≤ (1 - p) ^ k) ∧
    (∀ m n : ℕ, 0 < m → p = 1 / (m : ℝ) →
      totalVariationDist (firstSuccessLaw a d (n * m)) μ ≤ Real.exp (-(n : ℝ)))

end MathlibExt.Probability.TotalVariationDistance

end
