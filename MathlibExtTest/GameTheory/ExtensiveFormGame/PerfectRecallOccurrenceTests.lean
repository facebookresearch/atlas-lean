/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecallOccurrence

/-! Examples for own pasts at decision occurrences.

* Forgetting one's own first choice puts two occurrences of one information set after different
  own pasts, so perfect recall fails.
* A hidden chance move followed by an opponent's move and then the focal player's single
  information set: every occurrence of that set has empty own past, so perfect recall holds,
  proved through the occurrence-level characterization.
* `occursAfter_iff_exists_occurrence` in both directions.
* The nonemptiness hypothesis of `perfectRecall_iff_ownPast_eq` cannot be dropped: if the
  repeated information set has no legal action, there are no terminal histories, so perfect
  recall along terminal histories holds vacuously although the two occurrences have different
  own pasts. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.PerfectRecallOccurrence

open MathlibExt.GameTheory ExtensiveFormGame

noncomputable section

/-! ### Forgetting one's own first choice -/

/-- One player; information sets and actions are both Booleans. -/
abbrev G := ExtensiveFormGame Unit (fun _ => Bool) (fun _ _ => Bool)

/-- The second decision, at information set `true`. -/
def second : G := .decision () true fun _ => .terminal fun _ => 0

/-- The player chooses at `false` and then, without remembering that choice, at `true`. -/
def forgetful : G := .decision () false fun _ => second

/-- The occurrence of the second decision after first choice `a`. -/
def secondAfter (a : Bool) : forgetful.Occurrence :=
  (some ⟨a, second.root⟩ : Option (Σ _ : Bool, second.Occurrence))

theorem rootLabel_secondAfter (a : Bool) :
    (forgetful.subtreeAt (secondAfter a)).rootLabel = some ⟨(), true⟩ :=
  rfl

theorem ownPast_secondAfter (a : Bool) : forgetful.ownPast () (secondAfter a) = [⟨false, a⟩] := by
  simp [forgetful, secondAfter, second, ownPast, root]

theorem not_forgetful_perfectRecall : ¬ forgetful.PerfectRecall () := fun hr => by
  have := perfectRecall_iff_ownPast_eq.1 hr true (secondAfter false) (secondAfter true)
    (rootLabel_secondAfter false) (rootLabel_secondAfter true)
  rw [ownPast_secondAfter, ownPast_secondAfter] at this
  simp at this

/-! ### `occursAfter_iff_exists_occurrence` in both directions -/

/-- From an occurrence to `OccursAfter`. -/
theorem forgetful_occursAfter (a : Bool) : OccursAfter () true forgetful [⟨false, a⟩] :=
  occursAfter_iff_exists_occurrence.2 ⟨secondAfter a, rootLabel_secondAfter a,
    ownPast_secondAfter a⟩

/-- From `OccursAfter`, built from its constructors, back to an occurrence. -/
theorem forgetful_exists_occurrence (a : Bool) :
    ∃ o : forgetful.Occurrence, (forgetful.subtreeAt o).rootLabel = some ⟨(), true⟩ ∧
      forgetful.ownPast () o = [⟨false, a⟩] := by
  have h := OccursAfter.decision (i := ()) (h := true) (j := ()) (h' := false)
    (next := fun _ : Bool => second) a (OccursAfter.here (next := fun _ => .terminal fun _ => 0))
  rw [ownMove_self, List.singleton_append] at h
  exact occursAfter_iff_exists_occurrence.1 h

/-! ### Hidden chance and an opponent's move: perfect recall holds -/

/-- Two players: `0` is the focal player, `1` the opponent; each has one information set. -/
abbrev H := ExtensiveFormGame (Fin 2) (fun _ => Unit) (fun _ _ => Bool)

/-- The focal player's decision, followed by terminal histories. -/
def focalMove : H := .decision 0 () fun _ => .terminal fun _ => 0

/-- The opponent moves first, unobserved by the focal player. -/
def opponentThenFocal : H := .decision 1 () fun _ => focalMove

/-- A hidden chance move with an arbitrary law precedes both. -/
def hiddenGame (law : PMF (Fin 2)) : H := .chance law fun _ => opponentThenFocal

/-- Every occurrence of the focal player's information set has empty own past, whatever the
hidden chance outcome and the opponent's move. -/
theorem ownPast_hiddenGame_eq_nil (law : PMF (Fin 2)) (o : (hiddenGame law).Occurrence)
    (ho : ((hiddenGame law).subtreeAt o).rootLabel = some ⟨0, ()⟩) :
    (hiddenGame law).ownPast 0 o = [] := by
  change Option (Σ _ : Fin 2, Option (Σ _ : Bool, Option (Σ _ : Bool, PUnit))) at o
  rcases o with _ | ⟨c, _ | ⟨b, _ | ⟨a, u⟩⟩⟩
  · simp [hiddenGame, subtreeAt, rootLabel] at ho
  · simp [hiddenGame, opponentThenFocal, subtreeAt, rootLabel] at ho
  · rfl
  · simp [hiddenGame, opponentThenFocal, focalMove, subtreeAt, rootLabel] at ho

/-- **Positive direction**: perfect recall of the focal player, proved from the
occurrence-level characterization. -/
theorem hiddenGame_perfectRecall (law : PMF (Fin 2)) : (hiddenGame law).PerfectRecall 0 :=
  perfectRecall_iff_ownPast_eq.2 fun _ o o' ho ho' => by
    rw [ownPast_hiddenGame_eq_nil law o ho, ownPast_hiddenGame_eq_nil law o' ho']

/-! ### Boundary: no legal action at a repeated information set -/

/-- Actions: two at information set `false`, none at information set `true`. -/
def EmptyAct : Unit → Bool → Type
  | _, false => Bool
  | _, true => Empty

/-- A game whose second information set has no legal action. -/
abbrev E := ExtensiveFormGame Unit (fun _ => Bool) EmptyAct

/-- The decision at information set `true`, with no legal action. -/
def stuck : E := .decision () true fun e => Empty.elim e

/-- The player chooses at `false` and then reaches `true` whatever it chose. -/
def vacuous : E := .decision () false fun _ => stuck

/-- The occurrence of information set `true` after first choice `a`. -/
def stuckAfter (a : Bool) : vacuous.Occurrence :=
  (some ⟨a, stuck.root⟩ : Option (Σ _ : Bool, stuck.Occurrence))

theorem rootLabel_stuckAfter (a : Bool) :
    (vacuous.subtreeAt (stuckAfter a)).rootLabel = some ⟨(), true⟩ :=
  rfl

theorem ownPast_stuckAfter (a : Bool) : vacuous.ownPast () (stuckAfter a) = [⟨false, a⟩] := by
  simp only [vacuous, stuckAfter, stuck, ownPast, root, List.append_nil]
  exact ownMove_self (A := EmptyAct) () false a

/-- There is no terminal history. -/
theorem isEmpty_vacuous_leaf : IsEmpty vacuous.Leaf :=
  ⟨fun l => by
    change Σ a : Bool, stuck.Leaf at l
    obtain ⟨_, e, _⟩ := l
    exact Empty.elim e⟩

/-- Perfect recall along terminal histories holds vacuously. -/
theorem vacuous_perfectRecall : vacuous.PerfectRecall () :=
  fun l => isEmpty_vacuous_leaf.elim l

/-- The two occurrences of information set `true` have different own pasts. -/
theorem not_forall_ownPast_eq_vacuous :
    ¬ ∀ (h : Bool) (o o' : vacuous.Occurrence), (vacuous.subtreeAt o).rootLabel = some ⟨(), h⟩ →
      (vacuous.subtreeAt o').rootLabel = some ⟨(), h⟩ →
        vacuous.ownPast () o = vacuous.ownPast () o' := fun h => by
  have := h true (stuckAfter false) (stuckAfter true) (rootLabel_stuckAfter false)
    (rootLabel_stuckAfter true)
  rw [ownPast_stuckAfter, ownPast_stuckAfter] at this
  exact Bool.false_ne_true (eq_of_heq (Sigma.mk.inj (List.cons.inj this).1).2)

/-- So the nonemptiness hypothesis of `perfectRecall_iff_ownPast_eq` cannot be dropped. -/
theorem vacuous_perfectRecall_not_iff_ownPast_eq :
    ¬ (vacuous.PerfectRecall () ↔
      ∀ (h : Bool) (o o' : vacuous.Occurrence), (vacuous.subtreeAt o).rootLabel = some ⟨(), h⟩ →
        (vacuous.subtreeAt o').rootLabel = some ⟨(), h⟩ →
          vacuous.ownPast () o = vacuous.ownPast () o') :=
  fun h => not_forall_ownPast_eq_vacuous (h.1 vacuous_perfectRecall)

end

end MathlibExtTest.GameTheory.ExtensiveFormGame.PerfectRecallOccurrence
