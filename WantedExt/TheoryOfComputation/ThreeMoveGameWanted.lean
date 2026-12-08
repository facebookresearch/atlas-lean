/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.SimpleExistence
public import Mathlib.Computability.RE

@[expose] public section

set_option autoImplicit false

namespace Cslib.ThreeMoveGameWanted

/-- **Some three-move game has a winning strategy but no computable one.**
Players A and B alternately choose natural numbers, starting with A and
with perfect information. There is a computable winner function on the
ordered triple of moves, where `false` means A wins and `true` means B wins,
such that B has a total winning strategy but no computable winning strategy.
B's move depends only on A's first move and must win against every first
and third move.

Sources: M. O. Rabin, "Effective computability of winning strategies",
*Contributions to the Theory of Games, Volume III* (1957), pp. 147–157,
doi:10.1515/9781400882151-008; B. Poonen, "Undecidable problems: a sampler",
arXiv:1204.0299v2, Theorem 14.2 and Section 14.1. -/
theorem_wanted three_move_game_exists :
    ∃ W : ℕ × ℕ × ℕ → Bool, Computable W ∧
      (∃ w : ℕ → ℕ, ∀ (x₁ x₃ : ℕ), W (x₁, w x₁, x₃) = true) ∧
      ¬ ∃ w : ℕ → ℕ, Computable w ∧
        ∀ (x₁ x₃ : ℕ), W (x₁, w x₁, x₃) = true

end Cslib.ThreeMoveGameWanted
