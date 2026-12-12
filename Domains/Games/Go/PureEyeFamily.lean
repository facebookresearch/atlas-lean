/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.BoardValidity

@[expose] public section

/-! Pure-eye witnesses with multiple protected boundary chains and shared
rooms. This module proves chain protection and owner-fill legality. Reserve preservation, mop-up scoring and the complete strategy
are proved in the subsequent PureEyePreservation, PureEyeScoring and PureEyeStrategy modules. -/
namespace Go.PureEyeFamily
variable {rows cols : Nat}

structure Core (rows cols : Nat) where
  seed : Point rows cols
  stones : Finset (Point rows cols)
  deriving DecidableEq

structure Geometry (rows cols : Nat) where
  cores : Finset (Core rows cols)
  rooms : Finset (Finset (Point rows cols))
  separate : ∀ a ∈ rooms, ∀ b ∈ rooms, a ≠ b → Disjoint a b
  boundary : ∀ room ∈ rooms, ∀ p ∈ room, ∀ q,
    Adjacent p q → q ∉ room → q ∈ cores.biUnion Core.stones
  vital : ∀ room ∈ rooms, ∀ p ∈ room,
    ∃ core ∈ cores, ∃ q ∈ core.stones, Adjacent p q
  eyes : ∀ core ∈ cores, ∃ a ∈ rooms, ∃ b ∈ rooms, a ≠ b ∧
    (∀ p ∈ a, ∃ q ∈ core.stones, Adjacent p q) ∧
    (∀ p ∈ b, ∃ q ∈ core.stones, Adjacent p q)

def Geometry.wall (g : Geometry rows cols) : Finset (Point rows cols) :=
  g.cores.biUnion Core.stones

def Geometry.territory (g : Geometry rows cols) : Finset (Point rows cols) :=
  g.rooms.biUnion id

def Geometry.securePoints (g : Geometry rows cols) : Finset (Point rows cols) :=
  g.wall ∪ g.territory

def Holds (g : Geometry rows cols) (owner : Color) (b : Board rows cols) : Prop :=
  (∀ core ∈ g.cores, b core.seed = some owner ∧ core.stones ⊆ b.component core.seed) ∧
  (∀ room ∈ g.rooms, ∃ p ∈ room, b p = none)

instance (g : Geometry rows cols) (owner : Color) : DecidablePred (Holds g owner) := by
  intro b
  unfold Holds
  infer_instance

theorem wall_color {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    (holds : Holds g owner b) {p : Point rows cols} (member : p ∈ g.wall) : b p = some owner := by
  obtain ⟨core, chosen, inside⟩ := Finset.mem_biUnion.mp member
  have h := holds.1 core chosen
  exact (b.component_color (h.2 inside)).symm.trans h.1

theorem two_liberties {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    (holds : Holds g owner b) {core : Core rows cols} (chosen : core ∈ g.cores) :
    ∃ p q, p ∈ b.liberties (b.component core.seed) ∧
      q ∈ b.liberties (b.component core.seed) ∧ p ≠ q := by
  obtain ⟨a, aRoom, z, zRoom, distinctRooms, aVital, zVital⟩ := g.eyes core chosen
  obtain ⟨p, pRoom, pEmpty⟩ := holds.2 a aRoom
  obtain ⟨q, qRoom, qEmpty⟩ := holds.2 z zRoom
  obtain ⟨r, rCore, rAdjacent⟩ := aVital p pRoom
  obtain ⟨t, tCore, tAdjacent⟩ := zVital q qRoom
  have connected := (holds.1 core chosen).2
  refine ⟨p, q, ?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pEmpty,
      r, connected rCore, adjacent_symm rAdjacent⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, qEmpty,
      t, connected tCore, adjacent_symm tAdjacent⟩
  · intro equal
    subst q
    exact Finset.disjoint_left.mp (g.separate a aRoom z zRoom distinctRooms) pRoom qRoom

theorem owner_room_joins_core {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    (holds : Holds g owner b) {room : Finset (Point rows cols)} (chosen : room ∈ g.rooms)
    {p : Point rows cols} (inside : p ∈ room) (occupied : b p = some owner) :
    ∃ core ∈ g.cores, p ∈ b.component core.seed := by
  obtain ⟨core, coreChosen, q, qCore, adjacent⟩ := g.vital room chosen p inside
  have h := holds.1 core coreChosen
  have qColor := (b.component_color (h.2 qCore)).symm.trans h.1
  exact ⟨core, coreChosen,
    b.component_closed (h.2 qCore) ⟨adjacent_symm adjacent, qColor.trans occupied.symm⟩⟩

theorem owner_in_protected_chain {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    (holds : Holds g owner b) {p : Point rows cols} (inside : p ∈ g.securePoints)
    (occupied : b p = some owner) : ∃ core ∈ g.cores, p ∈ b.component core.seed := by
  rcases Finset.mem_union.mp inside with wall | territory
  · obtain ⟨core, chosen, member⟩ := Finset.mem_biUnion.mp wall
    exact ⟨core, chosen, (holds.1 core chosen).2 member⟩
  · obtain ⟨room, chosen, member⟩ := Finset.mem_biUnion.mp territory
    exact owner_room_joins_core holds chosen member occupied

/-- All protected wall stones and room owner fills survive the actual
opponent-capture stage, including shared-boundary regions. -/
theorem protected_survives_opponent_capture {g : Geometry rows cols} {owner : Color}
    {b : Board rows cols} (holds : Holds g owner b) {p played : Point rows cols}
    (inside : p ∈ g.securePoints) (occupied : b p = some owner) (empty : b played = none) :
    let placed := b.set played (some owner.other)
    (placed.erase (placed.capturedBy owner.other played)) p = some owner := by
  obtain ⟨core, chosen, member⟩ := owner_in_protected_chain holds inside occupied
  obtain ⟨a, z, aLib, zLib, distinct⟩ := two_liberties holds chosen
  exact Board.chain_survives_opponent_capture (holds.1 core chosen).1 empty aLib zLib distinct member

/-- This constructs a genuinely legal Sanko fill using both the suicide test
and exact history protection. Reserve preservation is proved separately in PureEyePreservation. -/
theorem legal_owner_fill {g : Geometry rows cols} {s : State rows cols}
    (holds : Holds g s.toMove s.board) (playing : s.phase = .playing)
    (protection : s.territoryProtected s.toMove g.territory)
    {room : Finset (Point rows cols)} (chosen : room ∈ g.rooms)
    {played : Point rows cols} (inside : played ∈ room) (empty : s.board played = none) :
    s.Legal Rules.sanko (.place played) := by
  obtain ⟨core, coreChosen, a, aCore, adjacent⟩ := g.vital room chosen played inside
  have h := holds.1 core coreChosen
  have anchor : ∃ q ∈ s.board.component core.seed, Adjacent played q :=
    ⟨a, h.2 aCore, adjacent⟩
  have inTerritory : played ∈ g.territory := Finset.mem_biUnion.mpr ⟨room, chosen, inside⟩
  obtain ⟨p, q, pLib, qLib, distinct⟩ := two_liberties holds coreChosen
  by_cases equal : p = played
  · exact s.legal_sanko_anchor_place playing protection inTerritory empty h.1 anchor qLib
      (by intro e; exact distinct (equal.trans e.symm))
  · exact s.legal_sanko_anchor_place playing protection inTerritory empty h.1 anchor pLib equal

end Go.PureEyeFamily
