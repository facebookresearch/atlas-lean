/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Combinatorics.BallsIntoBins

/-!
# Maximum load of balls into bins
-/

namespace MathlibExt.Probability.Combinatorics.BallsIntoBins

open Filter ProbabilityTheory Real

/-- **Maximum load of balls into bins.** Throw `n` balls independently and uniformly into
`n` bins. For every real `c > 0`, there is a real constant `C` such that, for all sufficiently
large `n`, the probability that some bin receives at least `C ln n / ln ln n` balls is at most
`n ^ (-c)`. The uniform law on placements `Fin n → Fin n` models the independent uniform
choices of the balls.

Source: A. Gupta, *Advanced Algorithms*, lecture notes for CMU 15-850, Fall 2020,
<https://www.cs.cmu.edu/~15850/notes/cmu850-f20.pdf>. -/
public theorem_wanted exists_eventually_measureReal_exists_le_load_le_wanted
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (uniformOn (Set.univ : Set (Fin n → Fin n))).real
        {f | ∃ j, C * log n / log (log n) ≤ load f j} ≤ (n : ℝ) ^ (-c)

end MathlibExt.Probability.Combinatorics.BallsIntoBins
