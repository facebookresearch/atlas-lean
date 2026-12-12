/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.MachineLearning.PACLearning.VersionSpace
public import MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning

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
(`learnerWins_isFinitelyDecidable`, proved in
`MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning`).

Rounds are counted from `0`: a play is `p : ℕ → X × Bool`. In the online-learning reading,
`η` is the label opposite to the learner's prediction, so an adversary keeping the version
space nonempty forces a mistake in every round (cf.
`Cslib.MachineLearning.OnlineClassification.regret`).

This declaration states the adversary's payoff set only; it does not formalize the turn order
within a round or the opposite-prediction reading as separate claims.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GaleStewartLearning

open Set

/-- **Winning plays for the adversary** in the learning game `𝔊`: every play outside
`learnerWins`. `P_A` wins exactly when the version space stays nonempty after every finite
number of rounds. -/
def adversaryWins {X : Type*} (H : Set (X → Bool)) : Set (ℕ → X × Bool) :=
  (learnerWins H)ᶜ

end Cslib.MachineLearning.GaleStewartLearning
