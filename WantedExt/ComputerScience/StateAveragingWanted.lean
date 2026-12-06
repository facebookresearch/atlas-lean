/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Advantage
public import MathlibExt.Probability.TotalVariationDistance

@[expose] public section

namespace Cslib.Crypto.Framework

open MeasureTheory MathlibExt.Probability.TotalVariationDistance
open scoped Cslib.Probability.PMF

/-- **Averaging bound for games with a common first stage.** For Boolean continuations `G₀`
and `G₁`, with `true` counted as a win, the advantage after sampling from a common law `μ₁`
is at most the probability-weighted sum of the conditional advantages. If the first law is
instead `μ₀`, add the total variation distance between the first-stage laws; the expectation
still uses `μ₁`. The refinement requires a measurable space with measurable singletons.
Total variation uses the supremum of absolute differences of measurable-event probabilities.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Theorems 3.10–3.11; V. Shoup, *Sequences of Games: A Tool for Taming Complexity in
Security Proofs*, IACR Cryptology ePrint Archive, Report 2004/332, 2004. -/
theorem_wanted advantage_bind_le {S : Type*} (μ₁ : PMF S) (G₀ G₁ : S → PMF Bool) :
    (advantage (μ₁.bind G₀) (μ₁.bind G₁) ≤ ∑' s, (μ₁ s).toReal * advantage (G₀ s) (G₁ s)) ∧
    ∀ [MeasurableSpace S] [MeasurableSingletonClass S] (μ₀ : PMF S),
      advantage (μ₀.bind G₀) (μ₁.bind G₁) ≤ totalVariationDist μ₀.toMeasure μ₁.toMeasure +
        ∑' s, (μ₁ s).toReal * advantage (G₀ s) (G₁ s)

end Cslib.Crypto.Framework

end
