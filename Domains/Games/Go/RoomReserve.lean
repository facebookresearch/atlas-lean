/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.CaptureInvariant

@[expose] public section

namespace Go.Board
variable {rows cols : Nat}

/-- Filling an enemy chain's unique liberty captures it in the actual engine. -/
theorem capturedBy_of_single_liberty {b : Board rows cols} {owner : Color}
    {seed played : Point rows cols} (occupied : b seed = some owner.other)
    (vacant : b played = none)
    (single : b.liberties (b.component seed) = {played}) :
    seed ∈ (b.set played (some owner)).capturedBy owner played := by
  let placed := b.set played (some owner)
  have sameChain : placed.component seed = b.component seed := by
    simpa [placed] using component_set_opponent occupied vacant
  have noLib : placed.liberties (placed.component seed) = ∅ := by
    rw [sameChain]
    by_contra nonzero
    obtain ⟨q, member⟩ := Finset.ne_empty_iff_nonempty.mp nonzero
    obtain ⟨_, empty, a, aChain, adjacent⟩ := Finset.mem_filter.mp member
    have different : q ≠ played := by
      intro equal
      subst q
      simp [placed, Board.set_self] at empty
    have oldEmpty : b q = none := by simpa [placed, Board.set, different] using empty
    have oldLib : q ∈ b.liberties (b.component seed) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, oldEmpty, a, aChain, adjacent⟩
    have equal : q = played := by simpa [single] using oldLib
    exact different equal
  have lastLib : played ∈ b.liberties (b.component seed) := by simp [single]
  obtain ⟨_, _, a, aChain, adjacent⟩ := Finset.mem_filter.mp lastLib
  have aColor : b a = some owner.other := (b.component_color aChain).symm.trans occupied
  have different : a ≠ played := by
    intro equal
    rw [equal, vacant] at aColor
    cases aColor
  have placedColor : placed a = some owner.other := by
    simpa [placed, Board.set, different] using aColor
  have aIn : a ∈ placed.component seed := by simpa [sameChain] using aChain
  have equal := placed.component_eq_of_mem aIn
  have seedIn : seed ∈ placed.component a := by
    rw [equal]
    exact placed.root_mem_flood seed _
  have emptyLib : placed.liberties (placed.component a) = ∅ := by rw [equal]; exact noLib
  refine Finset.mem_biUnion.mpr ⟨a,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacent_symm adjacent⟩, ?_⟩
  change seed ∈ if placed a = some owner.other ∧ placed.liberties (placed.component a) = ∅
    then placed.component a else ∅
  rw [ite_eq_left ⟨placedColor, emptyLib⟩]
  exact seedIn

end Go.Board

namespace Go.HealthyRooms
variable {rows cols : Nat}

/-- A White chain's liberties are also confined to its room: a vacant point
cannot lie in the room's owner-colored boundary. -/
theorem opponent_liberties_in_room {b : Board rows cols} {owner : Color}
    {room core : Finset (Point rows cols)}
    (boundary : ∀ p ∈ room, ∀ q, Adjacent p q → q ∉ room → q ∈ core)
    (coreColor : ∀ p ∈ core, b p = some owner)
    {seed : Point rows cols} (inside : seed ∈ room) (opponent : b seed = some owner.other) :
    b.liberties (b.component seed) ⊆ room := by
  have chain := opponent_component_in_room boundary coreColor inside opponent
  intro q member
  obtain ⟨_, vacant, a, aChain, adjacent⟩ := Finset.mem_filter.mp member
  by_contra outside
  have own := coreColor q (boundary a (chain aChain) q adjacent outside)
  rw [vacant] at own
  cases own

/-- In a room with one empty point, every live opponent chain has that point
as its unique liberty. This hypothesis is about the actual board liberties. -/
theorem opponent_unique_liberty {b : Board rows cols} {owner : Color}
    {room core : Finset (Point rows cols)}
    (boundary : ∀ p ∈ room, ∀ q, Adjacent p q → q ∉ room → q ∈ core)
    (coreColor : ∀ p ∈ core, b p = some owner)
    {seed played : Point rows cols} (inside : seed ∈ room)
    (opponent : b seed = some owner.other)
    (singleEmpty : ∀ p ∈ room, b p = none → p = played)
    (liberty : (b.liberties (b.component seed)).Nonempty) :
    b.liberties (b.component seed) = {played} := by
  have bounded := opponent_liberties_in_room boundary coreColor inside opponent
  obtain ⟨q, qLib⟩ := liberty
  have qEqual := singleEmpty q (bounded qLib) (Finset.mem_filter.mp qLib).2.1
  apply Finset.Subset.antisymm
  · intro p member
    exact Finset.mem_singleton.mpr
      (singleEmpty p (bounded member) (Finset.mem_filter.mp member).2.1)
  · intro p member
    have equal : p = played := Finset.mem_singleton.mp member
    subst p
    simpa [qEqual] using qLib

end Go.HealthyRooms
