/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Game

/-!
# Parallel repetition of projection games

The value of the `k`-fold parallel repetition of a projection game whose value is at most
`1 - γ` tends to `0` as `k` grows, uniformly over games.

Source: I. Dinur and D. Steurer, "Analytical approach to parallel repetition", STOC 2014,
Theorem 1.4 (for projection games, `val(G^k) ≤ (2 √v / (1 + v))^(k/2)` when `val(G) ≤ v`); R. Raz,
"A parallel repetition theorem", SIAM Journal on Computing 27 (1998), 763-803.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

namespace IGame

/-- **Parallel repetition drives the value of projection games to zero.** For all `γ > 0` and
`η > 0` there is `k` such that every well-formed projection game of value at most `1 - γ` has a
`k`-fold parallel repetition of value at most `η`.

Source: I. Dinur and D. Steurer, "Analytical approach to parallel repetition", STOC 2014,
Theorem 1.4. -/
theorem exists_pow_valueAtMost (γ η : ℝ) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ k : ℕ, ∀ G : IGame, G.WellFormed → G.ValueAtMost (1 - γ) → (G.pow k).ValueAtMost η := by
  sorry

end IGame

end Cslib.Complexity.Hastad
