/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BlackwellApproachability
public import MathlibExt.GameTheory.BlackwellResponseHalfspace

namespace MathlibExt.GameTheory.BlackwellApproachability

open Convexity

/-- **Necessity in Blackwell's theorem.** For finite action types `I` and `J`, with `I`
nonempty, a vector payoff `m` in a real inner product space, and a nonempty complete convex
target `S`, failure of the response condition gives a fixed column mixture `q` and a
positive distance gap `δ`. Every positive-horizon average of expected mixed payoffs against
`q` stays at distance at least `δ` from `S`, for every sequence of row mixtures.
Completeness is required only of `S` as a subset.

Source: David Blackwell, "An analog of the minimax theorem for vector payoffs",
Pacific Journal of Mathematics 6(1) (1956), 1–8, §3, Theorem 3 and Corollary 2. -/
public theorem_wanted blackwell_necessity_uniform_gap {I J E : Type*}
    [Fintype I] [Fintype J] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : I → J → E) (S : Set E)
    (hS : S.Nonempty) (hcomplete : IsComplete S) (hconv : Convex ℝ S)
    (hno_response : ¬ (∀ q : StdSimplex ℝ J, ∃ p : StdSimplex ℝ I,
      (∑ j, q.weights j • mixedPayoff m p.weights j) ∈ S)) :
    ∃ q : StdSimplex ℝ J, ∃ δ : ℝ, 0 < δ ∧
      ∀ T : ℕ, 1 ≤ T → ∀ p : ℕ → StdSimplex ℝ I,
        δ ≤ Metric.infDist
          (average (fun t => ∑ j, q.weights j • mixedPayoff m (p t).weights j) T) S

end MathlibExt.GameTheory.BlackwellApproachability
