/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.MachineLearning.PACLearning.VersionSpace

/-!
# The learning game is a Gale–Stewart game (wanted statement)

A Gale–Stewart game is an infinite two-player game of perfect information in which the players
`P_A` and `P_L` alternate moves and `P_L` wins exactly on the plays in a set `W` that is
finitely decidable: every play in `W` has a finite prefix forcing every continuation into `W`
(`IsFinitelyDecidable`); `P_A` wins every play outside `W`.

For a concept class `H ⊆ {0,1}^X`, the version space after finitely many labeled examples is
`Cslib.MachineLearning.PACLearning.VersionSpace`. In the learning game `𝔊`, each round `P_A`
plays `ξ ∈ X` and then `P_L` plays `η ∈ {0,1}`; `P_L` wins in the first round with an empty
version space (`learnerWins`), and `P_A` wins if this never happens (`adversaryWins`). The
winning set of `P_L` is finitely decidable, so `𝔊` is a Gale–Stewart game
(`learnerWins_isFinitelyDecidable`).

Rounds are counted from `0`: a play is `p : ℕ → X × Bool`. In the online-learning reading,
`η` is the label opposite to the learner's prediction, so an adversary keeping the version
space nonempty forces a mistake in every round (cf.
`Cslib.MachineLearning.OnlineClassification.regret`).

This declaration states the payoff sets and their finite decidability only; it does not
formalize the turn order within a round or the opposite-prediction reading as separate claims.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GaleStewartLearning

open Set

/-- **Finite decidability of a winning set.** A set `W` of infinite plays is finitely decidable
when every play in `W` has a finite prefix forcing every continuation into `W`: from some round
`n` on, only the first `n` moves matter. This is the Gale–Stewart condition on the winning set
of `P_L` (Bousquet et al., *A Theory of Universal Learning*, STOC (2021), arXiv:2011.04483,
Section 3.2). -/
def IsFinitelyDecidable {A : Type*} (W : Set (ℕ → A)) : Prop :=
  ∀ p ∈ W, ∃ n, ∀ q, (∀ i < n, q i = p i) → q ∈ W

/-- **Winning plays for the learner** in the learning game `𝔊`: the plays on which the version
space `Cslib.MachineLearning.PACLearning.VersionSpace` of `H` is empty after some finite number
of rounds. `P_L` wins in round `τ` when `H_{ξ₁,η₁,…,ξ_τ,η_τ} = ∅`; the finite sample is the
round pairs `p i` for `i : Fin n`. -/
def learnerWins {X : Type*} (H : Set (X → Bool)) : Set (ℕ → X × Bool) :=
  {p | ∃ n, Cslib.MachineLearning.PACLearning.VersionSpace H (fun i : Fin n => p i) = ∅}

/-- **Winning plays for the adversary** in the learning game `𝔊`: every play outside
`learnerWins`. `P_A` wins exactly when the version space stays nonempty after every finite
number of rounds. -/
def adversaryWins {X : Type*} (H : Set (X → Bool)) : Set (ℕ → X × Bool) :=
  (learnerWins H)ᶜ

/-- **The learning game is a Gale–Stewart game.** For every concept class `H ⊆ {0,1}^X`, the
winning set `learnerWins H` of `P_L` in the learning game `𝔊` is finitely decidable: once the
version space is empty after some rounds, it stays empty whatever follows. This states finite
decidability of the payoff set, not determinacy of the game. Source: O. Bousquet, S. Hanneke,
S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal Learning*, STOC (2021),
arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
theorem_wanted learnerWins_isFinitelyDecidable {X : Type*} (H : Set (X → Bool)) :
    IsFinitelyDecidable (learnerWins H)

end Cslib.MachineLearning.GaleStewartLearning
