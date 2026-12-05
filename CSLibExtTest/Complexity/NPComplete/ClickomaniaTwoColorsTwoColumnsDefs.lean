/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Clickomania

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : Board) :
    clickomaniaTwoColorsTwoColumnsDec (bitEncode i) = true ↔
      WellFormed i ∧ ClickomaniaFeasible i := by
  simp [clickomaniaTwoColorsTwoColumnsDec, bitDecode_bitEncode]

/-- Blocks of one group have one color. -/
private theorem inGroup_color {B : Board} {p q : ℕ × ℕ} (h : InGroup B p q) :
    colorAt B q = colorAt B p := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact hs.2.1.symm.trans ih

/-- A board without two edge-adjacent blocks of one color has only singleton groups. -/
private theorem inGroup_eq {B : Board} (hB : ∀ p q, ¬ SameColorAdj B p q) {p q : ℕ × ℕ}
    (h : InGroup B p q) : q = p := by
  induction h with
  | refl => rfl
  | tail _ hs _ => exact absurd hs (hB _ _)

/-- A nonempty board with only singleton groups admits no move, so it cannot be cleared. -/
private theorem not_feasible_of_no_adj {B : Board} (hne : B ≠ [])
    (hB : ∀ p q, ¬ SameColorAdj B p q) : ¬ ClickomaniaFeasible B := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨B', ⟨p, -, ⟨q, hqp, hg⟩, -⟩, -⟩
  · exact hne h
  · exact hqp (inGroup_eq hB hg)

/-- The board `[[0, 1], [0, 1]]`: two columns, color `0` at the bottom and `1` on top. -/
private abbrev twoByTwo : Board := [[0, 1], [0, 1]]

/-- Clicking the bottom-left block removes the bottom row (both `0`'s, adjacent across the
columns); the `1`'s fall, leaving `[[1], [1]]`. -/
private theorem click_twoByTwo : click twoByTwo (0, 0) = [[1], [1]] := by
  have g10 : InGroup twoByTwo (0, 0) (1, 0) :=
    Relation.ReflTransGen.single ⟨by decide, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have n01 : ¬ InGroup twoByTwo (0, 0) (0, 1) := fun h => by
    have := inGroup_color h
    simp [colorAt] at this
  have n11 : ¬ InGroup twoByTwo (0, 0) (1, 1) := fun h => by
    have := inGroup_color h
    simp [colorAt] at this
  have g00 : InGroup twoByTwo (0, 0) (0, 0) := Relation.ReflTransGen.refl
  simp [click, List.range_succ, g00, g10, n01, n11]

/-- Clicking either block of `[[1], [1]]` removes both columns. -/
private theorem click_ones : click [[1], [1]] (0, 0) = [] := by
  have g10 : InGroup [[1], [1]] (0, 0) (1, 0) :=
    Relation.ReflTransGen.single ⟨by decide, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have g00 : InGroup [[1], [1]] (0, 0) (0, 0) := Relation.ReflTransGen.refl
  simp [click, List.range_succ, g00, g10]

/-- `[[0, 1], [0, 1]]` is cleared in two moves. -/
private theorem twoByTwo_feasible : ClickomaniaFeasible twoByTwo := by
  refine Relation.ReflTransGen.head ⟨(0, 0), by decide, ⟨(1, 0), by decide,
    Relation.ReflTransGen.single ⟨by decide, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩,
    click_twoByTwo.symm⟩ (Relation.ReflTransGen.single ⟨(0, 0), by decide, ⟨(1, 0), by decide,
    Relation.ReflTransGen.single ⟨by decide, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩,
    click_ones.symm⟩)

/-- The colors of `[[0, 1]]`: `0` at `(0, 0)`, `1` at `(0, 1)`, no block elsewhere. -/
private theorem colorAt_col (p : ℕ × ℕ) (x : ℕ) (h : colorAt [[0, 1]] p = some x) :
    (p = (0, 0) ∧ x = 0) ∨ (p = (0, 1) ∧ x = 1) := by
  obtain ⟨a, b⟩ := p
  rcases a with _ | a <;> rcases b with _ | _ | b <;> simp_all [colorAt]

/-- In `[[0, 1]]` the two blocks differ in color, so no two blocks of one color are adjacent. -/
private theorem col_no_adj : ∀ p q, ¬ SameColorAdj [[0, 1]] p q := by
  rintro p q ⟨hs, heq, hadj⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have hp := colorAt_col p x hx
  have hq := colorAt_col q x (heq ▸ hx)
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp_all

/-- `[[0, 1], [0, 1]]` has two columns and the colors `0` and `1`. -/
private theorem twoByTwo_wellFormed : WellFormed twoByTwo :=
  ⟨by unfold Clickomania.WellFormed; decide, by decide, 0, 1, by decide⟩

/-- The decision problem accepts `[[0, 1], [0, 1]]`, cleared in two moves. -/
example : clickomaniaTwoColorsTwoColumnsDec (bitEncode twoByTwo) = true := by
  simp [clickomaniaTwoColorsTwoColumnsDec, bitDecode_bitEncode, twoByTwo_wellFormed,
    twoByTwo_feasible]

/-- It rejects the well-formed board `[[0, 1]]`: both groups are single blocks, so no move is
allowed. -/
example : WellFormed [[0, 1]] ∧
    clickomaniaTwoColorsTwoColumnsDec (bitEncode ([[0, 1]] : Board)) = false :=
  ⟨⟨by unfold Clickomania.WellFormed; decide, by decide, 0, 1, by decide⟩, by
    simp [clickomaniaTwoColorsTwoColumnsDec, bitDecode_bitEncode,
      not_feasible_of_no_adj (by decide) col_no_adj]⟩

/-- Malformed: three columns. The three blocks of color `0` form one group, so one click clears
the board and the parent's checks and the feasibility predicate accept it; the bound of two
columns rejects it. -/
example : Clickomania.WellFormed [[0], [0], [0]] ∧ ClickomaniaFeasible [[0], [0], [0]] ∧
    ¬ WellFormed [[0], [0], [0]] := by
  have s01 : SameColorAdj [[0], [0], [0]] (0, 0) (1, 0) :=
    ⟨by decide, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have s12 : SameColorAdj [[0], [0], [0]] (1, 0) (2, 0) :=
    ⟨by decide, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have g00 : InGroup [[0], [0], [0]] (0, 0) (0, 0) := Relation.ReflTransGen.refl
  have g10 : InGroup [[0], [0], [0]] (0, 0) (1, 0) := Relation.ReflTransGen.single s01
  have g20 : InGroup [[0], [0], [0]] (0, 0) (2, 0) := g10.tail s12
  have hc : click [[0], [0], [0]] (0, 0) = [] := by
    simp [click, List.range_succ, g00, g10, g20]
  exact ⟨by unfold Clickomania.WellFormed; decide,
    Relation.ReflTransGen.single ⟨(0, 0), by decide, ⟨(1, 0), by decide, g10⟩, hc.symm⟩,
    fun h => absurd h.2.1 (by decide)⟩

/-- Malformed: three colors in one column. -/
example : ¬ WellFormed [[0, 1, 2]] := by
  rintro ⟨-, -, a, b, h⟩
  have h0 := h [0, 1, 2] (by simp) 0 (by simp)
  have h1 := h [0, 1, 2] (by simp) 1 (by simp)
  have h2 := h [0, 1, 2] (by simp) 2 (by simp)
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : clickomaniaTwoColorsTwoColumnsDec [true] = false := by
  have h : bitDecode (α := Board) [true] = none := rfl
  simp [clickomaniaTwoColorsTwoColumnsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns
