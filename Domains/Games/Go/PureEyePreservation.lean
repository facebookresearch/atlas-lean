/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.PureEyeFamily

@[expose] public section

/-! Preservation of fixed pure-eye family reserves through the actual capture
boards. Full state/history/stopping strategy construction is separate. -/
namespace Go.PureEyeFamily
variable {rows cols : Nat}

/-- When an owner fill consumes a room's last empty point, an intruder is
captured and frees a new point. Owner fills are made only in intruded rooms. -/
theorem room_empty_after_owner_capture {b : Board rows cols} {owner : Color}
    {room wall : Finset (Point rows cols)}
    (boundary : ∀ p ∈ room, ∀ q, Adjacent p q → q ∉ room → q ∈ wall)
    (wallColor : ∀ p ∈ wall, b p = some owner) (valid : b.HasLiberties)
    (intruder : ∃ q ∈ room, b q = some owner.other)
    {played : Point rows cols} (empty : b played = none) :
    ∃ q ∈ room, b.placeAndCapture owner played q = none := by
  by_cases another : ∃ q ∈ room, b q = none ∧ q ≠ played
  · obtain ⟨q, member, vacant, different⟩ := another
    exact ⟨q, member, Board.placeAndCapture_empty_of_other vacant different⟩
  · have singleEmpty : ∀ q ∈ room, b q = none → q = played := by
      intro q member vacant
      by_contra different
      exact another ⟨q, member, vacant, different⟩
    obtain ⟨q, member, occupied⟩ := intruder
    have single := HealthyRooms.opponent_unique_liberty boundary wallColor member occupied
      singleEmpty (valid q (by simp [occupied]))
    have captured := Board.capturedBy_of_single_liberty occupied empty single
    have freed := (b.set played (some owner)).erase_mem captured
    exact ⟨q, member, freed⟩

/-- Every core keeps its stones and connectivity, while every fixed room
keeps an empty point after an owner fill in an intruded room. -/
theorem holds_after_owner_capture {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) (valid : b.HasLiberties)
    {room : Finset (Point rows cols)} (chosen : room ∈ g.rooms)
    (intruder : ∃ q ∈ room, b q = some owner.other)
    {played : Point rows cols} (inside : played ∈ room) (empty : b played = none) :
    Holds g owner (b.placeAndCapture owner played) := by
  constructor
  · intro core coreChosen
    have h := holds.1 core coreChosen
    refine ⟨Board.placeAndCapture_retains_own empty h.1, ?_⟩
    exact h.2.trans (Board.component_subset_of_stones h.1
      (fun _ color => Board.placeAndCapture_retains_own empty color))
  · intro other otherChosen
    by_cases same : room = other
    · subst other
      exact room_empty_after_owner_capture (g.boundary room chosen)
        (fun _ h => wall_color holds h) valid intruder empty
    · obtain ⟨q, member, vacant⟩ := holds.2 other otherChosen
      have different : q ≠ played := by
        intro equal
        subst q
        exact Finset.disjoint_left.mp (g.separate room chosen other otherChosen same) inside member
      exact ⟨q, member, Board.placeAndCapture_empty_of_other vacant different⟩

/-- A legal opponent placement cannot consume a room's last empty point.
The wall and all room owner fills survive, so that placement would be suicide. -/
theorem room_empty_after_opponent_capture {g : Geometry rows cols} {b : Board rows cols}
    {owner : Color} (holds : Holds g owner b) {played : Point rows cols} (empty : b played = none)
    (newLiberty : ((b.placeAndCapture owner.other played).liberties
      ((b.placeAndCapture owner.other played).component played)).Nonempty)
    {room : Finset (Point rows cols)} (chosen : room ∈ g.rooms) :
    ∃ q ∈ room, b.placeAndCapture owner.other played q = none := by
  let after := b.placeAndCapture owner.other played
  by_cases another : ∃ q ∈ room, b q = none ∧ q ≠ played
  · obtain ⟨q, member, vacant, different⟩ := another
    exact ⟨q, member, Board.placeAndCapture_empty_of_other vacant different⟩
  · have singleEmpty : ∀ q ∈ room, b q = none → q = played := by
      intro q member vacant
      by_contra different
      exact another ⟨q, member, vacant, different⟩
    obtain ⟨q, member, vacant⟩ := holds.2 room chosen
    have equal := singleEmpty q member vacant
    subst q
    have wallAfter : ∀ r ∈ g.wall, after r = some owner := by
      intro r rWall
      exact protected_survives_opponent_capture holds (Finset.mem_union_left _ rWall)
        (wall_color holds rWall) empty
    have noEmpty : ∀ r ∈ room, after r ≠ none := by
      intro r rRoom vacantAfter
      by_cases equal : r = played
      · subst r
        have color : after played = some owner.other := Board.placeAndCapture_played b owner.other played
        rw [vacantAfter] at color
        cases color
      · cases oldColor : b r with
        | none => exact equal (singleEmpty r rRoom oldColor)
        | some c =>
          by_cases own : c = owner
          · subst c
            have color : after r = some owner := protected_survives_opponent_capture holds
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨room, chosen, rRoom⟩)) oldColor empty
            rw [vacantAfter] at color
            cases color
          · have other : c = owner.other := by cases c <;> cases owner <;> simp_all [Color.other]
            have color : after r = some owner.other :=
              Board.placeAndCapture_retains_own empty (by simpa [other] using oldColor)
            rw [vacantAfter] at color
            cases color
    have placedColor : after played = some owner.other := Board.placeAndCapture_played b owner.other played
    have confined := HealthyRooms.opponent_liberties_in_room (g.boundary room chosen)
      wallAfter member placedColor
    obtain ⟨r, rLib⟩ := newLiberty
    exact False.elim (noEmpty r (confined rLib) (Finset.mem_filter.mp rLib).2.1)

/-- An entire protected core chain survives, including its seed even when a
witness lists only a subset of that chain's stones. -/
theorem core_chain_survives_opponent_capture {g : Geometry rows cols} {b : Board rows cols}
    {owner : Color} (holds : Holds g owner b) {core : Core rows cols} (chosen : core ∈ g.cores)
    {played p : Point rows cols} (empty : b played = none) (member : p ∈ b.component core.seed) :
    b.placeAndCapture owner.other played p = some owner := by
  obtain ⟨a, z, aLib, zLib, distinct⟩ := two_liberties holds chosen
  exact Board.chain_survives_opponent_capture (holds.1 core chosen).1 empty aLib zLib distinct member

theorem holds_after_opponent_capture {g : Geometry rows cols} {b : Board rows cols}
    {owner : Color} (holds : Holds g owner b) {played : Point rows cols} (empty : b played = none)
    (newLiberty : ((b.placeAndCapture owner.other played).liberties
      ((b.placeAndCapture owner.other played).component played)).Nonempty) :
    Holds g owner (b.placeAndCapture owner.other played) := by
  constructor
  · intro core chosen
    have retained := fun p h => core_chain_survives_opponent_capture holds chosen (p := p) empty h
    exact ⟨retained core.seed (b.root_mem_flood core.seed _),
      (holds.1 core chosen).2.trans (Board.component_subset_of_component_retained retained)⟩
  · intro room chosen
    exact room_empty_after_opponent_capture holds empty newLiberty chosen

end Go.PureEyeFamily
