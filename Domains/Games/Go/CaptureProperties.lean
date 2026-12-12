/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Play

@[expose] public section

/-! Rectangular capture facts needed by static strategy proofs. These are facts
about the actual engine, not an alternate life/death oracle. -/
namespace Go.Board
variable {rows cols : Nat}

theorem component_eq_of_mem (b : Board rows cols) {seed q : Point rows cols}
    (member : seed ∈ b.component q) : b.component seed = b.component q := by
  apply Finset.Subset.antisymm
  · intro p inside
    apply (b.mem_component_iff q p).mpr
    exact ((b.mem_component_iff q seed).mp member).trans
      ((b.mem_component_iff seed p).mp inside)
  · intro p inside
    apply (b.mem_component_iff seed p).mpr
    exact ((b.mem_component_iff q seed).mp member).symm.trans
      ((b.mem_component_iff q p).mp inside)

theorem component_subset_of_closed (b : Board rows cols) {seed : Point rows cols}
    {region : Finset (Point rows cols)} (root : seed ∈ region)
    (closed : ∀ p ∈ region, ∀ q, b.colorGraph.Adj p q → q ∈ region) :
    b.component seed ⊆ region := by
  have flood : ∀ n, b.flood seed n ⊆ region := by
    intro n
    induction n with
    | zero => simpa [Board.flood] using root
    | succ n ih =>
        intro q member
        rcases Finset.mem_union.mp member with member | member
        · exact ih member
        · obtain ⟨p, member, edge⟩ := (Finset.mem_filter.mp member).2
          exact closed p (ih member) q edge
  exact flood (rows * cols)

/-- Adding stones of one color cannot disconnect its existing chain. -/
theorem component_subset_of_stones {b b' : Board rows cols} {seed : Point rows cols}
    {color : Color} (occupied : b seed = some color)
    (retained : ∀ p, b p = some color → b' p = some color) :
    b.component seed ⊆ b'.component seed := by
  have flood : ∀ n, b.flood seed n ⊆ b'.component seed := by
    intro n
    induction n with
    | zero =>
        intro q member
        have equal : q = seed := by simpa [Board.flood] using member
        subst q
        exact b'.root_mem_flood seed _
    | succ n ih =>
        intro q member
        rcases Finset.mem_union.mp member with member | member
        · exact ih member
        · obtain ⟨r, member, edge⟩ := (Finset.mem_filter.mp member).2
          have inChain : r ∈ b.component seed :=
            (b.mem_component_iff seed r).mpr (b.flood_sound seed n r member)
          have rColor : b r = some color := (b.component_color inChain).symm.trans occupied
          have qColor : b q = some color := edge.2.symm.trans rColor
          exact b'.component_closed (ih member)
            ⟨edge.1, (retained r rColor).trans (retained q qColor).symm⟩
  exact flood (rows * cols)

/-- A chain depends only on that color's stones, not on the opposite color. -/
theorem component_eq_of_color_agrees {b b' : Board rows cols} {seed : Point rows cols}
    {color : Color} (occupied : b seed = some color)
    (agrees : ∀ p, b p = some color ↔ b' p = some color) :
    b.component seed = b'.component seed :=
  Finset.Subset.antisymm
    (component_subset_of_stones occupied (fun p h => (agrees p).mp h))
    (component_subset_of_stones ((agrees seed).mp occupied) (fun p h => (agrees p).mpr h))

/-- Placing an opponent stone on a vacant point leaves this chain unchanged,
before captures. -/
theorem component_set_opponent {b : Board rows cols} {seed played : Point rows cols}
    {color : Color} (occupied : b seed = some color) (empty : b played = none) :
    (b.set played (some color.other)).component seed = b.component seed := by
  symm
  apply component_eq_of_color_agrees occupied
  intro p
  by_cases same : p = played
  · subst p
    simp [empty, Board.set_self, Color.other_ne]
  · simp [Board.set, same]

/-- Every point actually removed by the enemy-capture operation held an enemy stone. -/
theorem capturedBy_color {b : Board rows cols} {mover : Color} {played p : Point rows cols}
    (captured : p ∈ b.capturedBy mover played) : b p = some mover.other := by
  obtain ⟨q, _, member⟩ := Finset.mem_biUnion.mp captured
  split at member
  · rename_i condition
    exact (b.component_color member).symm.trans condition.1
  · simp at member

/-- A chain with a liberty cannot be removed by this capture operation. -/
theorem not_capturedBy_of_liberty {b : Board rows cols} {mover : Color}
    {played seed : Point rows cols} (liberty : (b.liberties (b.component seed)).Nonempty) :
    seed ∉ b.capturedBy mover played := by
  intro captured
  obtain ⟨q, _, member⟩ := Finset.mem_biUnion.mp captured
  split at member
  · rename_i condition
    have equal := b.component_eq_of_mem member
    rw [equal, condition.2] at liberty
    exact Finset.not_nonempty_empty liberty
  · simp at member

theorem erase_capturedBy_own {b : Board rows cols} {mover : Color}
    {played p : Point rows cols} (occupied : b p = some mover) :
    (b.erase (b.capturedBy mover played)) p = some mover := by
  have retained : p ∉ b.capturedBy mover played := by
    intro member
    have other := capturedBy_color member
    have impossible := Option.some.inj (other.symm.trans occupied)
    exact mover.other_ne impossible
  simp [Board.erase, retained, occupied]

end Go.Board
