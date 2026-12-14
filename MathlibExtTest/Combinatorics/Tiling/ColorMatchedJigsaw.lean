/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Tiling.ColorMatchedJigsaw
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExt.Combinatorics.ColorMatchedJigsawTests

open MetaMathlibExt MathlibExt.Combinatorics.ColorMatchedJigsaw

local instance : DecidableEq (latticeCell 2) := inferInstanceAs (DecidableEq (Fin 2 → ℤ))

/-- A color matches its opposite. -/
theorem matches_one_neg_one : Matches 1 (-1) := by simp [Matches]

/-- Two zeros do not match across an interior edge. -/
theorem not_matches_zero_zero : ¬ Matches 0 0 := by simp [Matches]

/-- Equal nonzero colors do not match. -/
theorem not_matches_one_one : ¬ Matches 1 1 := by simp [Matches]

/-- A quarter turn clockwise moves the top color to the right side. -/
theorem rotate_one : Piece.rotate 1 ![1, 2, 3, 4] = ![4, 1, 2, 3] := by
  funext d
  fin_cases d <;> simp [Piece.rotate]

/-- A half turn exchanges opposite sides. -/
theorem rotate_two : Piece.rotate 2 ![1, 2, 3, 4] = ![3, 4, 1, 2] := by
  funext d
  fin_cases d <;> simp [Piece.rotate]

/-- The cell above `(0, 0)` is `(0, 1)`. -/
theorem neighbor_up : neighbor ![0, 0] 0 = ![0, 1] := by
  funext j
  fin_cases j <;> simp [neighbor]

/-- The piece with color `0` on every side tiles the region of one cell. -/
theorem tileable_zero_piece : Tileable {fun _ => 0} := by
  refine ⟨{![0, 0]}, ⟨⟨![0, 0], Finset.mem_singleton_self _⟩, ?_⟩, fun _ => fun _ => 0, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    exact Relation.ReflTransGen.refl
  · intro x _
    exact ⟨fun _ => 0, Finset.mem_singleton_self _, 0, by funext d; simp [Piece.rotate]⟩
  · intro x hx d hd
    exfalso
    have hx' : x = ![0, 0] := Finset.mem_singleton.1 hx
    have hd' : neighbor x d = ![0, 0] := Finset.mem_singleton.1 hd
    subst hx'
    have h0 := congrFun hd' 0
    have h1 := congrFun hd' 1
    fin_cases d <;> simp [neighbor] at h0 h1
  · intro x _ d _
    rfl

/-- The cell with coordinates `(a, b)`. -/
def cell (a b : ℤ) : latticeCell 2 := ![a, b]

theorem cell_eq_iff {a b c e : ℤ} : cell a b = cell c e ↔ a = c ∧ b = e := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The cell across a side, by coordinates. -/
theorem neighbor_cell (a b : ℤ) (d : Fin 4) :
    neighbor (cell a b) d =
      cell (a + (![0, 1, 0, -1] : Fin 4 → ℤ) d) (b + (![1, 0, -1, 0] : Fin 4 → ℤ) d) := by
  funext j
  fin_cases j <;> fin_cases d <;> simp [neighbor, cell]

/-- The left piece of the domino: color `1` on its right side, `0` elsewhere. -/
def leftPiece : Piece := ![0, 1, 0, 0]

/-- The right piece of the domino: color `1̄ = -1` on its left side, `0` elsewhere. -/
def rightPiece : Piece := ![0, 0, 0, -1]

/-- Two pieces that match across their common edge tile the region of two adjacent cells: the
interior edge has the colors `1` and `-1`, the boundary edges `0`. -/
theorem tileable_domino : Tileable {leftPiece, rightPiece} := by
  let R : Finset (latticeCell 2) := {cell 0 0, cell 1 0}
  let t : latticeCell 2 → Piece := fun x => if x 0 = 0 then leftPiece else rightPiece
  have hR : ∀ x, x ∈ R ↔ x = cell 0 0 ∨ x = cell 1 0 := by
    intro x
    rw [Finset.mem_insert, Finset.mem_singleton]
  have ht0 : t (cell 0 0) = leftPiece := by simp [t, cell]
  have ht1 : t (cell 1 0) = rightPiece := by simp [t, cell]
  refine ⟨R, ⟨⟨cell 0 0, (hR _).2 (Or.inl rfl)⟩, ?_⟩, t, ?_, ?_, ?_⟩
  · have hadj : faceAdjacent 2 (cell 0 0) (cell 1 0) :=
      ⟨0, by intro j hj; fin_cases j <;> simp [cell] at hj ⊢, Or.inl (by simp [cell])⟩
    have hadj' : faceAdjacent 2 (cell 1 0) (cell 0 0) :=
      ⟨0, by intro j hj; fin_cases j <;> simp [cell] at hj ⊢, Or.inr (by simp [cell])⟩
    intro x hx y hy
    rcases (hR x).1 hx with rfl | rfl <;> rcases (hR y).1 hy with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hadj, hx, hy⟩
    · exact Relation.ReflTransGen.single ⟨hadj', hx, hy⟩
    · exact Relation.ReflTransGen.refl
  · intro x hx
    rcases (hR x).1 hx with rfl | rfl
    · exact ⟨leftPiece, by simp, 0, by rw [ht0]; funext d; simp [Piece.rotate]⟩
    · exact ⟨rightPiece, by simp, 0, by rw [ht1]; funext d; simp [Piece.rotate]⟩
  · intro x hx d hd
    rcases (hR x).1 hx with rfl | rfl <;> fin_cases d <;>
      simp [neighbor_cell, hR, cell_eq_iff, ht0, ht1, leftPiece, rightPiece, Matches] at hd ⊢
  · intro x hx d hd
    rcases (hR x).1 hx with rfl | rfl <;> fin_cases d <;>
      simp [neighbor_cell, hR, cell_eq_iff, ht0, ht1, leftPiece, rightPiece] at hd ⊢

end MathlibExt.Combinatorics.ColorMatchedJigsawTests
