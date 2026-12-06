/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.CorrelatedSampling
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory
open scoped BigOperators unitInterval

namespace MathlibExt.Probability.CorrelatedSampling

/-- **Holenstein's shared-seed correlated sampling.** For normalized probability vectors `p`
and `q` on a finite nonempty discrete measurable label type, `continuousSeed` is an i.i.d.
stream of uniform label-height pairs, independent of the input vectors. Each measurable
`continuousSample` returns the label at the first height strictly below its own probability;
the fixed default `d` is used only on a null no-hit event. Both marginals are exact, and the
probability of disagreement is at most `2 * δ / (1 + δ) ≤ 2 * δ`, where `δ` is total variation.

For a positive common denominator `L`, natural counts with total `L` represent probabilities
`c a / L`. The count-independent `rankingSeed` uniformly orders the entire `α × Fin L`;
`finiteSample` returns the label of the first cell with height strictly below its own count.
Both finite marginals are exact, and disagreement is at most twice total variation.

Sources: T. Holenstein, *Parallel Repetition: Simplifications and the No-Signaling Case*,
Theory of Computing 5 (2009), proof of Lemma 5.2 and Figure 1,
doi:10.4086/toc.2009.v005a008. For the finite minimum-ordering construction:
A. Z. Broder, S. C. Glassman, M. S. Manasse, and G. Zweig, *Syntactic clustering of the Web*,
Computer Networks and ISDN Systems 29 (1997), Section 3. -/
theorem_wanted correlatedSampling_sharedSeed {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (d : α) (p q : α → I) (hp : ∑ a, (p a : ℝ) = 1) (hq : ∑ a, (q a : ℝ) = 1) :
    let δ := MarkovMixing.tvDist (fun a ↦ (p a : ℝ)) (fun a ↦ (q a : ℝ))
    (ProbabilityTheory.iIndepFun (fun n (z : ℕ → α × I) ↦ z n) (continuousSeed α) ∧
      ∀ n : ℕ, (continuousSeed α).map (fun z ↦ z n) = pointLaw α) ∧
    Measurable (continuousSample d p) ∧ Measurable (continuousSample d q) ∧
    (continuousSeed α {z | firstHit (below p) z = none} = 0 ∧
      continuousSeed α {z | firstHit (below q) z = none} = 0) ∧
    (∀ a : α, ((continuousSeed α).map (continuousSample d p) {a}).toReal = (p a : ℝ) ∧
      ((continuousSeed α).map (continuousSample d q) {a}).toReal = (q a : ℝ)) ∧
    ((continuousSeed α {z | continuousSample d p z ≠ continuousSample d q z}).toReal ≤
      2 * δ / (1 + δ) ∧ 2 * δ / (1 + δ) ≤ 2 * δ) ∧
    ∀ (L : ℕ) (hL : 0 < L) (c₁ c₂ : α → ℕ)
      (hc₁ : ∑ a, c₁ a = L) (hc₂ : ∑ a, c₂ a = L),
      let δL := MarkovMixing.tvDist (fun a ↦ (c₁ a : ℝ) / L) (fun a ↦ (c₂ a : ℝ) / L)
      (∀ a : α,
        ((rankingSeed (α × Fin L)).map (finiteSample c₁ hL hc₁) a).toReal = (c₁ a : ℝ) / L ∧
        ((rankingSeed (α × Fin L)).map (finiteSample c₂ hL hc₂) a).toReal = (c₂ a : ℝ) / L) ∧
      ((rankingSeed (α × Fin L)).toOuterMeasure {r |
        finiteSample c₁ hL hc₁ r ≠ finiteSample c₂ hL hc₂ r}).toReal ≤ 2 * δL

end MathlibExt.Probability.CorrelatedSampling
