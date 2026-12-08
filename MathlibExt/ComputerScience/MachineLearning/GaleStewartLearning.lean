/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VersionSpace

/-!
# The learning game is a Gale–Stewart game

A Gale–Stewart game is an infinite two-player game of perfect information in which `P_L`
wins exactly on the plays in a finitely decidable set: every winning play has a finite
prefix forcing every continuation to win as well
(`Cslib.MachineLearning.GaleStewartLearning.IsFinitelyDecidable`).

For a concept class `H ⊆ {0,1}^X`, the winning plays for the learner
(`Cslib.MachineLearning.GaleStewartLearning.learnerWins`) are those on which the version
space `Cslib.MachineLearning.PACLearning.VersionSpace` of `H` is empty after some finite
number of rounds; a play is `p : ℕ → X × Bool` with rounds counted from `0`.

## Main results

* `Cslib.MachineLearning.GaleStewartLearning.learnerWins_isFinitelyDecidable`: for every
  concept class `H ⊆ {0,1}^X`, the winning set of `P_L` in the learning game is finitely
  decidable: once the version space is empty after some rounds, it stays empty whatever
  follows.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1.
-/

@[expose] public section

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

/-- **The learning game is a Gale–Stewart game.** For every concept class `H ⊆ {0,1}^X`, the
winning set `learnerWins H` of `P_L` in the learning game `𝔊` is finitely decidable: once the
version space is empty after some rounds, it stays empty whatever follows. This states finite
decidability of the payoff set, not determinacy of the game. Source: O. Bousquet, S. Hanneke,
S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal Learning*, STOC (2021),
arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
public theorem learnerWins_isFinitelyDecidable {X : Type*} (H : Set (X → Bool)) :
    IsFinitelyDecidable (learnerWins H) := by
  intro p hp
  obtain ⟨n, hn⟩ := hp
  refine ⟨n, fun q hq => ⟨n, ?_⟩⟩
  have hfun : (fun i : Fin n => q i) = fun i : Fin n => p i :=
    funext fun i => hq i.val i.2
  rw [hfun]
  exact hn

end Cslib.MachineLearning.GaleStewartLearning
