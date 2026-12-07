/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.CaptureProperties

@[expose] public section

/-! Chain-local preservation and two distinct liberty reserves, against the
actual capture operation. Reserves need not be singleton eyes; this module proves single-step preservation. The later pure-eye
modules prove reserve preservation and a winning mop-up strategy. -/
namespace Go.Board
variable {rows cols : Nat}

/-- Retaining this chain suffices to retain its connectivity, even if other
chains of the same color are removed elsewhere. -/
theorem component_subset_of_component_retained {b b' : Board rows cols}
    {seed : Point rows cols} {color : Color}
    (retained : ∀ p ∈ b.component seed, b' p = some color) :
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
          have rIn : r ∈ b.component seed :=
            (b.mem_component_iff seed r).mpr (b.flood_sound seed n r member)
          have qIn := b.component_closed rIn edge
          exact b'.component_closed (ih member)
            ⟨edge.1, (retained r rIn).trans (retained q qIn).symm⟩
  exact flood (rows * cols)

/-- A remaining liberty protects every stone of the chain, not only its seed. -/
theorem component_not_capturedBy {b : Board rows cols} {mover : Color}
    {played seed : Point rows cols} (liberty : (b.liberties (b.component seed)).Nonempty)
    {p : Point rows cols} (member : p ∈ b.component seed) :
    p ∉ b.capturedBy mover played := by
  apply not_capturedBy_of_liberty
  rw [b.component_eq_of_mem member]
  exact liberty

/-- At least one of two distinct vacant liberties remains after a single
opponent placement. The two points may belong to larger healthy regions. -/
theorem liberty_after_opponent_of_two {b : Board rows cols} {seed p q played : Point rows cols}
    {owner : Color} (occupied : b seed = some owner) (empty : b played = none)
    (pLib : p ∈ b.liberties (b.component seed))
    (qLib : q ∈ b.liberties (b.component seed)) (distinct : p ≠ q) :
    ((b.set played (some owner.other)).liberties
      ((b.set played (some owner.other)).component seed)).Nonempty := by
  rw [component_set_opponent occupied empty]
  have keep : ∀ r ∈ b.liberties (b.component seed), r ≠ played →
      r ∈ (b.set played (some owner.other)).liberties (b.component seed) := by
    intro r member different
    obtain ⟨_, vacant, adjacent⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Board.set, different] using vacant,
      adjacent⟩
  by_cases same : p = played
  · exact ⟨q, keep q qLib (by intro h; exact distinct (same.trans h.symm))⟩
  · exact ⟨p, keep p pLib same⟩

/-- The actual opponent-capture stage retains the entire protected chain.
This still requires separate proofs of full move legality and eye maintenance. -/
theorem chain_survives_opponent_capture {b : Board rows cols}
    {seed p q played : Point rows cols} {owner : Color}
    (occupied : b seed = some owner) (empty : b played = none)
    (pLib : p ∈ b.liberties (b.component seed))
    (qLib : q ∈ b.liberties (b.component seed)) (distinct : p ≠ q)
    {stone : Point rows cols} (member : stone ∈ b.component seed) :
    let placed := b.set played (some owner.other)
    (placed.erase (placed.capturedBy owner.other played)) stone = some owner := by
  have surviving := liberty_after_opponent_of_two occupied empty pLib qLib distinct
  have placedMember : stone ∈ (b.set played (some owner.other)).component seed := by
    simpa only [component_set_opponent occupied empty] using member
  have retained := component_not_capturedBy (mover := owner.other) (played := played) surviving placedMember
  have stoneColor := (b.component_color member).symm.trans occupied
  have different : stone ≠ played := by
    intro equal
    rw [equal, empty] at stoneColor
    cases stoneColor
  dsimp only
  rw [Board.erase, ite_eq_right retained]
  simp [Board.set, different, stoneColor]

end Go.Board
