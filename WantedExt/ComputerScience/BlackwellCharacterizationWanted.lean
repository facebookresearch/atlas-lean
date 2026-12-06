/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BlackwellApproachability

/-!
# Blackwell's response and halfspace characterization
-/

open scoped BigOperators
open MathlibExt.GameTheory.BlackwellApproachability (mixedPayoff)

namespace MathlibExt.GameTheory.BlackwellApproachabilityWanted

/-- **Blackwell's characterization.** For finite nonempty action sets and a vector payoff in
a real inner product space, let `S` be nonempty, complete and convex. Every mixed column action
admits a mixed row response whose expected payoff lies in `S` if and only if every closed
halfspace containing `S` admits a single mixed row action keeping the expected payoff in that
halfspace against every pure column action. The two-sided payoff averages `mixedPayoff` over
the column weights. Completeness is required only of `S`, with no finite-dimensionality
assumption on the ambient space.

Source: David Blackwell, "An analog of the minimax theorem for vector payoffs",
Pacific Journal of Mathematics 6 (1956), 1–8. -/
public theorem_wanted blackwell_characterization {I J E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : I × J → E) (S : Set E)
    (hne : S.Nonempty) (hcomplete : IsComplete S) (hconvex : Convex ℝ S) :
    (∀ q : Convexity.StdSimplex ℝ J, ∃ p : Convexity.StdSimplex ℝ I,
      (∑ j, q.weights j • mixedPayoff (fun i j => m (i, j)) p.weights j) ∈ S) ↔
      ∀ (w : E) (c : ℝ), (∀ x ∈ S, inner ℝ w x ≤ c) →
        ∃ p : Convexity.StdSimplex ℝ I,
          ∀ j : J, inner ℝ w (mixedPayoff (fun i j => m (i, j)) p.weights j) ≤ c

end MathlibExt.GameTheory.BlackwellApproachabilityWanted
