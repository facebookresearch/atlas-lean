/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.HealthyRooms
public import Domains.Games.Go.StaticHistory

@[expose] public section

namespace Go.Board
variable {rows cols : Nat}

def placeAndCapture (b : Board rows cols) (mover : Color) (played : Point rows cols) :
    Board rows cols :=
  let placed := b.set played (some mover)
  placed.erase (placed.capturedBy mover played)

@[simp] theorem placeAndCapture_played (b : Board rows cols) (mover : Color)
    (played : Point rows cols) : b.placeAndCapture mover played played = some mover := by
  exact erase_capturedBy_own (Board.set_self b played (some mover))


theorem placeAndCapture_empty_of_other {b : Board rows cols} {mover : Color}
    {played p : Point rows cols} (vacant : b p = none) (different : p ≠ played) :
    b.placeAndCapture mover played p = none := by
  dsimp [placeAndCapture, erase]
  split <;> simp [Board.set, different, vacant]

theorem placeAndCapture_retains_own {b : Board rows cols} {mover : Color}
    {played p : Point rows cols} (vacant : b played = none) (occupied : b p = some mover) :
    b.placeAndCapture mover played p = some mover := by
  have different : p ≠ played := by
    intro equal
    rw [equal, vacant] at occupied
    cases occupied
  apply erase_capturedBy_own
  simpa [Board.set, different] using occupied

theorem liberty_of_chain_retained {b b' : Board rows cols} {owner : Color}
    {seed p : Point rows cols} (member : p ∈ b.liberties (b.component seed))
    (vacant : b' p = none)
    (retained : ∀ q ∈ b.component seed, b' q = some owner) :
    p ∈ b'.liberties (b'.component seed) := by
  obtain ⟨_, _, q, qChain, adjacent⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, vacant, q,
    component_subset_of_component_retained retained qChain, adjacent⟩


theorem liberty_after_anchor_placement {b : Board rows cols} {owner : Color}
    {seed played q : Point rows cols} (occupied : b seed = some owner)
    (vacant : b played = none)
    (anchor : ∃ a ∈ b.component seed, Adjacent played a)
    (reserve : q ∈ b.liberties (b.component seed)) (different : q ≠ played) :
    ((b.placeAndCapture owner played).liberties
      ((b.placeAndCapture owner played).component played)).Nonempty := by
  let after := b.placeAndCapture owner played
  have retained : ∀ a ∈ b.component seed, after a = some owner := by
    intro a member
    exact placeAndCapture_retains_own vacant ((b.component_color member).symm.trans occupied)
  obtain ⟨a, member, adjacent⟩ := anchor
  have aIn : a ∈ after.component seed := component_subset_of_component_retained retained member
  have playedColor : after played = some owner := placeAndCapture_played b owner played
  have playedIn : played ∈ after.component seed :=
    after.component_closed aIn ⟨adjacent_symm adjacent, (retained a member).trans playedColor.symm⟩
  have equal := after.component_eq_of_mem playedIn
  change (after.liberties (after.component played)).Nonempty
  rw [equal]
  refine ⟨q, liberty_of_chain_retained reserve ?_ retained⟩
  exact placeAndCapture_empty_of_other (Finset.mem_filter.mp reserve).2.1 different

end Go.Board

namespace Go.State
variable {rows cols : Nat}

theorem stone_result_sanko_facts {s : State rows cols} {played : Point rows cols}
    {b : Board rows cols} {prisoners : Prisoners}
    (stone : s.stoneResult? Rules.sanko played = some (b, prisoners)) :
    s.board played = none ∧ b = s.board.placeAndCapture s.toMove played ∧
      (b.liberties (b.component played)).Nonempty := by
  by_cases vacant : s.board played = none
  · let after := s.board.placeAndCapture s.toMove played
    have calculate : s.stoneResult? Rules.sanko played =
        if after.liberties (after.component played) = ∅ then none else
        some (after, s.prisoners.add s.toMove
          ((s.board.set played (some s.toMove)).capturedBy s.toMove played).card) := by
      simp [stoneResult?, Rules.sanko, vacant, after, Board.placeAndCapture]
      split <;> simp_all
    rw [calculate] at stone
    split at stone
    · simp at stone
    · rename_i nonzero
      have equal := (Prod.mk.inj (Option.some.inj stone)).1
      refine ⟨vacant, equal.symm, ?_⟩
      rw [←equal]
      exact Finset.ne_empty_iff_nonempty.mp nonzero
  · simp [stoneResult?, vacant] at stone


theorem stone_result_sanko_of_liberty {s : State rows cols} {played : Point rows cols}
    (vacant : s.board played = none)
    (liberty : ((s.board.placeAndCapture s.toMove played).liberties
      ((s.board.placeAndCapture s.toMove played).component played)).Nonempty) :
    s.stoneResult? Rules.sanko played = some (s.board.placeAndCapture s.toMove played,
      s.prisoners.add s.toMove
        ((s.board.set played (some s.toMove)).capturedBy s.toMove played).card) := by
  have nonzero := Finset.ne_empty_iff_nonempty.mpr liberty
  dsimp only [Board.placeAndCapture] at nonzero
  simp [stoneResult?, Rules.sanko, vacant, nonzero, Board.placeAndCapture]


theorem legal_sanko_anchor_place (s : State rows cols) (playing : s.phase = .playing)
    {territory : Finset (Point rows cols)}
    (protection : s.territoryProtected s.toMove territory)
    {played seed q : Point rows cols} (inside : played ∈ territory)
    (vacant : s.board played = none) (occupied : s.board seed = some s.toMove)
    (anchor : ∃ a ∈ s.board.component seed, Adjacent played a)
    (reserve : q ∈ s.board.liberties (s.board.component seed)) (different : q ≠ played) :
    s.Legal Rules.sanko (.place played) := by
  have liberty := Board.liberty_after_anchor_placement occupied vacant anchor reserve different
  have stone := stone_result_sanko_of_liberty vacant liberty
  exact ⟨_, s.legal_place_of_territory_protected playing protection inside vacant stone
    (Board.placeAndCapture_played s.board s.toMove played)⟩

end Go.State

namespace Go.HealthyRooms
variable {rows cols : Nat}

theorem legal_owner_fill {g : Geometry rows cols} {s : State rows cols}
    (holds : Holds g s.toMove s.board) (playing : s.phase = .playing)
    {territory : Finset (Point rows cols)}
    (protection : s.territoryProtected s.toMove territory)
    {played : Point rows cols} (room : played ∈ g.room₁ ∨ played ∈ g.room₂)
    (inside : played ∈ territory) (vacant : s.board played = none) :
    s.Legal Rules.sanko (.place played) := by
  have anchor : ∃ a ∈ s.board.component g.seed, Adjacent played a := by
    rcases room with first | second
    · obtain ⟨a, core, adjacent⟩ := g.vital₁ played first
      exact ⟨a, holds.2.1 core, adjacent⟩
    · obtain ⟨a, core, adjacent⟩ := g.vital₂ played second
      exact ⟨a, holds.2.1 core, adjacent⟩
  obtain ⟨a, z, aLib, zLib, distinct⟩ := two_liberties holds
  by_cases equal : a = played
  · exact s.legal_sanko_anchor_place playing protection inside vacant holds.1 anchor zLib
      (by intro h; exact distinct (equal.trans h.symm))
  · exact s.legal_sanko_anchor_place playing protection inside vacant holds.1 anchor aLib equal

end Go.HealthyRooms
