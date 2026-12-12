/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.RoomReserve
public import Domains.Games.Go.Termination

@[expose] public section

/-! Occupied-chain liberty invariants for actual Sanko play. -/
namespace Go.Board
variable {rows cols : Nat}

/-- Every occupied connected chain has a liberty on a legal play-out board. -/
def HasLiberties (b : Board rows cols) : Prop :=
  ∀ p, b p ≠ none → (b.liberties (b.component p)).Nonempty

instance (b : Board rows cols) : Decidable b.HasLiberties := by
  unfold HasLiberties
  infer_instance

theorem empty_hasLiberties : (Board.empty : Board rows cols).HasLiberties := by
  simp [HasLiberties, Board.empty]

/-- Capture removes complete chains. -/
theorem capturedBy_component_closed {b : Board rows cols} {mover : Color}
    {played seed q : Point rows cols} (captured : seed ∈ b.capturedBy mover played)
    (member : q ∈ b.component seed) : q ∈ b.capturedBy mover played := by
  obtain ⟨a, neighbor, chainMember⟩ := Finset.mem_biUnion.mp captured
  split at chainMember
  · rename_i condition
    have equal := b.component_eq_of_mem chainMember
    refine Finset.mem_biUnion.mpr ⟨a, neighbor, ?_⟩
    rw [ite_eq_left condition, ←equal]
    exact member
  · simp at chainMember

theorem component_disjoint_capture {b : Board rows cols} {mover : Color}
    {played seed : Point rows cols} (survives : seed ∉ b.capturedBy mover played)
    {q : Point rows cols} (member : q ∈ b.component seed) : q ∉ b.capturedBy mover played := by
  intro captured
  have seedIn : seed ∈ b.component q := by
    rw [b.component_eq_of_mem member]
    exact b.root_mem_flood seed _
  exact survives (capturedBy_component_closed captured seedIn)

/-- Erasing other chains cannot alter this chain. -/
theorem component_erase_eq {b : Board rows cols} {seed : Point rows cols} {owner : Color}
    (occupied : b seed = some owner) {removed : Finset (Point rows cols)}
    (retained : ∀ q ∈ b.component seed, q ∉ removed) :
    (b.erase removed).component seed = b.component seed := by
  have colors : ∀ q ∈ b.component seed, (b.erase removed) q = some owner := by
    intro q member
    simp [erase, retained q member, (b.component_color member).symm.trans occupied]
  have seedColor := colors seed (b.root_mem_flood seed _)
  apply Finset.Subset.antisymm
  · apply component_subset_of_stones seedColor
    intro q color
    by_cases removedQ : q ∈ removed
    · simp [erase, removedQ] at color
    · simpa [erase, removedQ] using color
  · exact component_subset_of_component_retained colors

theorem liberties_survive_erase {b : Board rows cols} {seed : Point rows cols} {owner : Color}
    (occupied : b seed = some owner) {removed : Finset (Point rows cols)}
    (retained : ∀ q ∈ b.component seed, q ∉ removed)
    (liberty : (b.liberties (b.component seed)).Nonempty) :
    ((b.erase removed).liberties ((b.erase removed).component seed)).Nonempty := by
  obtain ⟨p, member⟩ := liberty
  refine ⟨p, liberty_of_chain_retained (owner := owner) member ?_ ?_⟩
  · simp [erase, (Finset.mem_filter.mp member).2.1]
  · intro q member
    simp [erase, retained q member, (b.component_color member).symm.trans occupied]

/-- An enemy chain that survives capture must still have a liberty immediately
after placement. If its only old liberty was the played point, it is captured. -/
theorem enemy_liberty_after_placement {b : Board rows cols} {mover : Color}
    {played seed : Point rows cols} (valid : b.HasLiberties)
    (vacant : b played = none) (occupied : b seed = some mover.other)
    (survives : seed ∉ (b.set played (some mover)).capturedBy mover played) :
    ((b.set played (some mover)).liberties ((b.set played (some mover)).component seed)).Nonempty := by
  let placed := b.set played (some mover)
  have sameChain : placed.component seed = b.component seed := by
    simpa [placed] using component_set_opponent occupied vacant
  by_contra noLiberty
  have noLib : placed.liberties (placed.component seed) = ∅ := by
    by_contra nonzero
    exact noLiberty (Finset.ne_empty_iff_nonempty.mp nonzero)
  have bounded : b.liberties (b.component seed) ⊆ {played} := by
    intro p member
    by_cases equal : p = played
    · exact Finset.mem_singleton.mpr equal
    · obtain ⟨_, empty, a, aChain, adjacent⟩ := Finset.mem_filter.mp member
      have newLib : p ∈ placed.liberties (placed.component seed) := by
        rw [sameChain]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [placed, Board.set, equal] using empty,
          a, aChain, adjacent⟩
      simp [noLib] at newLib
  have oldLib : (b.liberties (b.component seed)).Nonempty := valid seed (by simp [occupied])
  obtain ⟨p, member⟩ := oldLib
  have equal : p = played := Finset.mem_singleton.mp (bounded member)
  have single : b.liberties (b.component seed) = {played} :=
    Finset.Subset.antisymm bounded (by
      intro q h
      have qEqual := Finset.mem_singleton.mp h
      subst q
      simpa [equal] using member)
  exact survives (capturedBy_of_single_liberty occupied vacant single)


/-- A surviving opponent chain keeps its placement-stage liberty after the
other captured chains are erased. -/
theorem enemy_liberty_after_capture {b : Board rows cols} {mover : Color}
    {played seed : Point rows cols} (valid : b.HasLiberties) (vacant : b played = none)
    (occupied : b.placeAndCapture mover played seed = some mover.other) :
    ((b.placeAndCapture mover played).liberties
      ((b.placeAndCapture mover played).component seed)).Nonempty := by
  let placed := b.set played (some mover)
  have survives : seed ∉ placed.capturedBy mover played := by
    intro captured
    have empty := placed.erase_mem captured
    change b.placeAndCapture mover played seed = none at empty
    rw [occupied] at empty
    cases empty
  have placedColor : placed seed = some mover.other := by
    have color := occupied
    change (placed.erase (placed.capturedBy mover played)) seed = some mover.other at color
    rw [Board.erase, ite_eq_right survives] at color
    exact color
  have different : seed ≠ played := by
    intro equal
    subst seed
    exact mover.other_ne (Option.some.inj (placedColor.symm.trans (Board.set_self b played (some mover))))
  have oldColor : b seed = some mover.other := by
    simpa [placed, Board.set, different] using placedColor
  have liberty := enemy_liberty_after_placement valid vacant oldColor survives
  exact liberties_survive_erase placedColor (fun _ h => component_disjoint_capture survives h) liberty

/-- Old owner chains either keep an unplayed liberty, or join the newly played
owner chain whose liberty is guaranteed by the suicide test. -/
theorem own_liberty_after_capture {b : Board rows cols} {mover : Color}
    {played seed : Point rows cols} (valid : b.HasLiberties) (vacant : b played = none)
    (occupied : b seed = some mover)
    (newLiberty : ((b.placeAndCapture mover played).liberties
      ((b.placeAndCapture mover played).component played)).Nonempty) :
    ((b.placeAndCapture mover played).liberties
      ((b.placeAndCapture mover played).component seed)).Nonempty := by
  let after := b.placeAndCapture mover played
  have retained : ∀ a ∈ b.component seed, after a = some mover := by
    intro a member
    exact placeAndCapture_retains_own vacant ((b.component_color member).symm.trans occupied)
  obtain ⟨q, qLib⟩ := valid seed (by simp [occupied])
  by_cases equal : q = played
  · subst q
    obtain ⟨_, _, a, aChain, adjacent⟩ := Finset.mem_filter.mp qLib
    have aIn : a ∈ after.component seed := component_subset_of_component_retained retained aChain
    have playedColor := placeAndCapture_played b mover played
    have playedIn : played ∈ after.component seed :=
      after.component_closed aIn ⟨adjacent, (retained a aChain).trans playedColor.symm⟩
    have chains := after.component_eq_of_mem playedIn
    have new : (after.liberties (after.component played)).Nonempty := newLiberty
    rw [chains] at new
    exact new
  · exact ⟨q, liberty_of_chain_retained qLib
      (placeAndCapture_empty_of_other (Finset.mem_filter.mp qLib).2.1 equal) retained⟩

/-- Once the new owner chain passes the suicide test, every occupied chain in
the resulting board has a liberty. -/
theorem placeAndCapture_hasLiberties {b : Board rows cols} {mover : Color}
    {played : Point rows cols} (valid : b.HasLiberties) (vacant : b played = none)
    (newLiberty : ((b.placeAndCapture mover played).liberties
      ((b.placeAndCapture mover played).component played)).Nonempty) :
    (b.placeAndCapture mover played).HasLiberties := by
  intro seed occupied
  by_cases equal : seed = played
  · subst seed
    exact newLiberty
  · cases color : b.placeAndCapture mover played seed with
    | none => exact False.elim (occupied color)
    | some c =>
      have oldColor : b seed = some c := by
        have h := color
        unfold placeAndCapture erase at h
        split at h
        · cases h
        · simpa [Board.set, equal] using h
      by_cases own : c = mover
      · subst c
        exact own_liberty_after_capture valid vacant oldColor newLiberty
      · have other : c = mover.other := by cases c <;> cases mover <;> simp_all [Color.other]
        exact enemy_liberty_after_capture valid vacant (by simpa [other] using color)

end Go.Board

namespace Go.State
variable {rows cols : Nat}

theorem stone_result_sanko_hasLiberties {s : State rows cols} {played : Point rows cols}
    {b : Board rows cols} {prisoners : Prisoners} (valid : s.board.HasLiberties)
    (stone : s.stoneResult? Rules.sanko played = some (b, prisoners)) : b.HasLiberties := by
  obtain ⟨vacant, equal, liberty⟩ := stone_result_sanko_facts stone
  rw [equal]
  exact Board.placeAndCapture_hasLiberties valid vacant (by simpa only [equal] using liberty)

theorem sanko_step_hasLiberties {s t : State rows cols} {m : Move rows cols}
    (valid : s.board.HasLiberties) (step : s.play? Rules.sanko m = some t) : t.board.HasLiberties := by
  cases phase : s.phase with
  | agreement => simp [play?, phase] at step
  | finished o => simp [play?, phase] at step
  | playing =>
      cases m with
      | place p =>
          cases result : s.stoneResult? Rules.sanko p with
          | none => simp [play?, phase, result] at step
          | some pair =>
              obtain ⟨b, prisoners⟩ := pair
              by_cases repeated : s.repetitionForbidden Rules.sanko b s.toMove.other true
              · simp [play?, phase, result, repeated] at step
              · have generated : s.advance Rules.sanko b prisoners false = t := by
                  simpa [play?, phase, result, repeated] using step
                rw [←generated, advance_stone_sanko]
                exact stone_result_sanko_hasLiberties valid result
      | pass =>
          have generated : s.advance Rules.sanko s.board s.prisoners true = t := by
            simpa [play?, phase, Rules.sanko] using step
          rw [←generated, advance_pass_sanko]
          split <;> exact valid
      | resign =>
          have generated : { s with phase := .finished (.resigned s.toMove) } = t := by
            simpa [play?, phase] using step
          rw [←generated]
          exact valid

/-- Every board reached by actual legal Sanko play from empty has a liberty
for each occupied chain, including stopped and resigned states. -/
theorem sanko_path_hasLiberties {rows cols : Nat} {moves t} {first : Color}
    (path : (Rules.sanko.playoutSpec rfl rows cols).Path (State.initial first) moves t) :
    t.board.HasLiberties :=
  GameSpec.Path.invariant (Rules.sanko.playoutSpec rfl rows cols) path
    (fun s => s.board.HasLiberties) Board.empty_hasLiberties
    (fun valid step => sanko_step_hasLiberties valid step)

end Go.State
