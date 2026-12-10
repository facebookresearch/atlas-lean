/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.SetBernoulli

/-! # Talagrand's discrete-convexity conjecture -/

namespace MathlibExt.Combinatorics.TalagrandDiscreteConvexityWanted

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators

/-- **Talagrand discrete convexity at the original density.** Fix $n \ge 1$, $0 < p < 1$
 and $k = 2^{75}$. Let `D` be any family of subsets of `Fin n` with Bernoulli-$p$ measure
 at least $1-1/k$; there is no monotonicity hypothesis. Call a set exceptional if it is
 contained in no union of exactly $k$ members of `D`. The members of the tuple may repeat.
 There is a finite family `G` of distinct generators such that every exceptional set
 contains a member of `G`, and the sum of $p^{|I|}$ over $I \in G$ is at most $1/2$ at the
 same density $p$.

 Source: OpenAI, *Talagrand's discrete-convexity conjecture*, September 23, 2026,
 [Theorem 1.1 and equation (1.1), p. 1][paper]. The statement scope was compared with the
 [pinned Lean comparator][comparator]; this version uses Mathlib's Bernoulli set measure.

 [paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Talagrands-discrete-convexity-conjecture-September-23-2026/paper.pdf
 [comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TalagrandDiscreteConvexity.lean#L46-L52 -/
public theorem_wanted talagrandDiscreteConvexity
    (n : ℕ) (hn : 1 ≤ n) (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (D : Set (Set (Fin n)))
    (hD : 1 - 1 / (2 : ℝ) ^ 75 ≤ (setBernoulli univ p).real D) :
    ∃ G : Finset (Set (Fin n)),
      (∀ S : Set (Fin n),
        (∀ f : Fin ((2 : ℕ) ^ 75) → Set (Fin n),
          (∀ i, f i ∈ D) → ¬ (S ⊆ ⋃ i, f i)) →
        ∃ s ∈ G, s ⊆ S) ∧
      (∑ s ∈ G, (p : ℝ) ^ s.ncard) ≤ 1 / 2

end MathlibExt.Combinatorics.TalagrandDiscreteConvexityWanted
