/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.LeafProbability

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [DecidableEq ι]

/-- **Reachability by one's own behavior.** An information set $h$ is reachable by a player's
own choices if it has a decision occurrence whose preceding personal moves have positive joint
probability under the player's behavior strategy. Chance and the opponents do not enter this
test. A label that never occurs is not reachable; at an occurring label, reachability fails
exactly when every occurrence has a preceding own move of probability zero.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §4.10, Definition 4.4, p. 124 (omitting a prescription
when the player's earlier choices rule out an information set), and §4.11, p. 130, which takes
the probability $\beta[\sigma]$ of a sequence $\sigma$ of the player's own moves to be the
product of their behavior probabilities and calls $h$ unreachable when the sequence leading to
$h$ has probability zero (there under perfect recall, so that this sequence is unique). This
definition asks for an occurrence of $h$ whose preceding own moves have nonzero product of
probabilities, so a label absent from the tree is not reachable. It does not test reach under
a full strategy profile. -/
def OwnPossible (t : ExtensiveFormGame ι I A) (i : ι) (β : BehaviorStrategy A i) (h : I i) : Prop :=
  ∃ p, OccursAfter i h t p ∧ ownReach β p ≠ 0

/-- **Off-path completions of a reduced behavior strategy.** Changing a player's prescriptions
only at information sets ruled out by that player's own previous choices leaves the joint law
of terminal histories unchanged against every fixed behavior profile of the other players.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §4.10, Definition 4.4 and the following example, p. 124
(arbitrary prescriptions when completing a strategy at an own-unreachable information set),
and §4.11, p. 130, in the proof of Kuhn's theorem (behaviour at such an information set never
matters, and a node's probability depends on the player only through the probability of her
own move sequence to it); §4.7, p. 116 makes the same remark for reduced pure strategies. This
theorem states the equality of terminal-history laws for any fixed behavior strategies of the
other players and chance laws, with agreement tested under the first strategy. It has no
perfect-recall hypothesis and does not condition on reaching any information set. -/
theorem behaviorDistribution_eq_of_agree_ownPossible (t : ExtensiveFormGame ι I A) (i : ι)
    (β γ : BehaviorStrategy A i) (agree : ∀ h, OwnPossible t i β h → β h = γ h)
    (σ : ∀ j, BehaviorStrategy A j) :
    t.behaviorDistribution (Function.update σ i β) =
      t.behaviorDistribution (Function.update σ i γ) := by
  ext l
  have pref (p : List (OwnMove A i)) (rest : List (OwnMove A i))
      (hp : t.trace i l = p ++ rest) : ownReach β p = ownReach γ p := by
    induction p using List.reverseRecOn generalizing rest with
    | nil => simp
    | append_singleton p x ih =>
      have hx : t.trace i l = p ++ x :: rest := by simpa using hp
      have pi := ih (x :: rest) hx
      simp only [ownReach_append, ownReach_cons, ownReach_nil, mul_one]
      by_cases hz : ownReach β p = 0
      · rw [← pi, hz, zero_mul, zero_mul]
      · rw [pi, agree x.1 ⟨p, occursAfter_of_trace_eq hx, hz⟩]
  rw [behaviorDistribution_apply, behaviorDistribution_apply, reach_eq_otherReach_mul_ownReach i,
    reach_eq_otherReach_mul_ownReach i, Function.update_self, Function.update_self,
    pref (t.trace i l) [] (by simp)]
  rw [otherReach_congr i (σ' := Function.update σ i γ) (fun j hj => by
    simp [Function.update_of_ne hj])]

end MathlibExt.GameTheory.ExtensiveFormGame
