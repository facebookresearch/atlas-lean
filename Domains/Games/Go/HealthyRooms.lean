/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.CaptureSafety

@[expose] public section

/-! Fixed healthy rooms may contain opponent stones and later owner fills.
Each point touches the protected core, and every neighbor outside its room
belongs to that core. Two disjoint rooms retain vacant reserves. This is the
geometry needed by pure-eye mop-up, rather than two singleton empty eyes.
Preservation of vacant reserves across full moves remains a separate theorem. -/
namespace Go.HealthyRooms
variable {rows cols : Nat}

structure Geometry (rows cols : Nat) where
  seed : Point rows cols
  core : Finset (Point rows cols)
  room₁ : Finset (Point rows cols)
  room₂ : Finset (Point rows cols)
  disjoint : Disjoint room₁ room₂
  boundary₁ : ∀ p ∈ room₁, ∀ q, Adjacent p q → q ∉ room₁ → q ∈ core
  boundary₂ : ∀ p ∈ room₂, ∀ q, Adjacent p q → q ∉ room₂ → q ∈ core
  vital₁ : ∀ p ∈ room₁, ∃ q ∈ core, Adjacent p q
  vital₂ : ∀ p ∈ room₂, ∃ q ∈ core, Adjacent p q

def Holds (g : Geometry rows cols) (owner : Color) (b : Board rows cols) : Prop :=
  b g.seed = some owner ∧ g.core ⊆ b.component g.seed ∧
    (∃ p ∈ g.room₁, b p = none) ∧ (∃ p ∈ g.room₂, b p = none)

theorem core_color {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    (holds : Holds g owner b) {p : Point rows cols} (inside : p ∈ g.core) :
    b p = some owner :=
  (b.component_color (holds.2.1 inside)).symm.trans holds.1

/-- Empty points in the two rooms provide distinct liberties of the same
protected chain, including when the rooms also contain opponent stones. -/
theorem two_liberties {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    (holds : Holds g owner b) :
    ∃ p q, p ∈ b.liberties (b.component g.seed) ∧
      q ∈ b.liberties (b.component g.seed) ∧ p ≠ q := by
  obtain ⟨p, pRoom, pEmpty⟩ := holds.2.2.1
  obtain ⟨q, qRoom, qEmpty⟩ := holds.2.2.2
  obtain ⟨a, aCore, aAdjacent⟩ := g.vital₁ p pRoom
  obtain ⟨z, zCore, zAdjacent⟩ := g.vital₂ q qRoom
  refine ⟨p, q, ?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pEmpty,
      a, holds.2.1 aCore, adjacent_symm aAdjacent⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, qEmpty,
      z, holds.2.1 zCore, adjacent_symm zAdjacent⟩
  · intro equal
    subst q
    exact Finset.disjoint_left.mp g.disjoint pRoom qRoom

/-- An opponent chain cannot escape a room through its permanent owner
boundary. This also applies to rooms containing newly added owner fills. -/
theorem opponent_component_in_room {b : Board rows cols} {owner : Color}
    {room core : Finset (Point rows cols)}
    (boundary : ∀ p ∈ room, ∀ q, Adjacent p q → q ∉ room → q ∈ core)
    (coreColor : ∀ p ∈ core, b p = some owner)
    {seed : Point rows cols} (inside : seed ∈ room) (opponent : b seed = some owner.other) :
    b.component seed ⊆ room := by
  have bounded : b.component seed ⊆ room.filter (fun p => b p = some owner.other) := by
    apply b.component_subset_of_closed
    · exact Finset.mem_filter.mpr ⟨inside, opponent⟩
    · intro p member q edge
      obtain ⟨pRoom, pColor⟩ := Finset.mem_filter.mp member
      have qColor : b q = some owner.other := edge.2.symm.trans pColor
      have qRoom : q ∈ room := by
        by_contra outside
        have own := coreColor q (boundary p pRoom q edge.1 outside)
        exact owner.other_ne (Option.some.inj (qColor.symm.trans own))
      exact Finset.mem_filter.mpr ⟨qRoom, qColor⟩
  intro p member
  exact (Finset.mem_filter.mp (bounded member)).1

/-- The actual capture stage of any opponent placement retains every stone
of the protected chain. Full move and room-reserve preservation are not assumed. -/
theorem chain_survives_opponent_capture {g : Geometry rows cols} {owner : Color}
    {b : Board rows cols} (holds : Holds g owner b) (played : Point rows cols)
    (empty : b played = none) {p : Point rows cols} (member : p ∈ b.component g.seed) :
    let placed := b.set played (some owner.other)
    (placed.erase (placed.capturedBy owner.other played)) p = some owner := by
  obtain ⟨a, z, aLib, zLib, distinct⟩ := two_liberties holds
  exact Board.chain_survives_opponent_capture holds.1 empty aLib zLib distinct member

end Go.HealthyRooms
