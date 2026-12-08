/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CrosswordPuzzleConstructionNoBlankSquaresDefs

namespace MetaMathlibExt.Complexity.NPComplete.CrosswordPuzzleConstructionNoBlankSquares

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CrosswordPuzzleConstruction
  (CrosswordPuzzleConstructionInstance CrosswordPuzzleConstructionFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CrosswordPuzzleConstructionInstance) :
    crosswordPuzzleConstructionNoBlankSquaresDec (bitEncode i) = true ↔ WellFormed i ∧ CrosswordPuzzleConstructionFeasible i := by
  simp [crosswordPuzzleConstructionNoBlankSquaresDec, bitDecode_bitEncode]

/-- A one-square puzzle: the words `W`, side `1`, and the one square `A = [[0]]`. -/
private abbrev one (W : List (List ℕ)) : CrosswordPuzzleConstructionInstance := (W, 1, [[false]])

/-- The only square to fill is `(0, 0)`. -/
private theorem one_fillable (W : List (List ℕ)) (r c : ℕ) :
    CrosswordPuzzleConstruction.Fillable (one W) r c ↔ r = 0 ∧ c = 0 := by
  rcases r with _ | r <;> rcases c with _ | c <;> simp [CrosswordPuzzleConstruction.Fillable]

/-- A maximal run in the one-square puzzle is the square `(0, 0)` alone. -/
private theorem one_run {a b : ℕ} (hab : a < b) (hall : ∀ c, a ≤ c → c < b → (a = 0 ∧ c = 0)) :
    a = 0 ∧ b = 1 := by
  have ha := (hall a le_rfl hab).2
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  have := (hall 1 (Nat.zero_le _) (by omega)).2
  omega

/-- The one-letter word `5` fills the square, across and down. -/
private theorem one_feasible : CrosswordPuzzleConstructionFeasible (one [[5]]) := by
  refine ⟨fun _ _ => 5, fun r a b hab hall _ _ => ?_, fun c a b hab hall _ _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := one_run hab fun c h1 h2 =>
      ⟨((one_fillable _ r a).1 (hall a le_rfl hab)).2, ((one_fillable _ r c).1 (hall c h1 h2)).2⟩
    simp
  · obtain ⟨rfl, rfl⟩ := one_run hab fun r h1 h2 =>
      ⟨((one_fillable _ a c).1 (hall a le_rfl hab)).1, ((one_fillable _ r c).1 (hall r h1 h2)).1⟩
    simp

/-- With only the word `56`, the one-square run spells no word. -/
private theorem two_not_feasible : ¬ CrosswordPuzzleConstructionFeasible (one [[5, 6]]) := by
  rintro ⟨f, hrow, -⟩
  have := hrow 0 0 1 (by decide) (fun c h1 h2 => (one_fillable _ 0 c).2 ⟨rfl, by omega⟩)
    (Or.inl rfl) (fun h => absurd ((one_fillable _ 0 1).1 h).2 (by decide))
  simp at this

/-- The decision problem accepts the one-square puzzle with the word `5`. -/
example : crosswordPuzzleConstructionNoBlankSquaresDec (bitEncode (one [[5]])) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold CrosswordPuzzleConstruction.WellFormed; decide, by decide⟩,
    one_feasible⟩

/-- It rejects the one-square puzzle with only the word `56`, a well-formed instance. -/
example : WellFormed (one [[5, 6]]) ∧
    crosswordPuzzleConstructionNoBlankSquaresDec (bitEncode (one [[5, 6]])) = false :=
  ⟨⟨by unfold CrosswordPuzzleConstruction.WellFormed; decide, by decide⟩, by
    simp [crosswordPuzzleConstructionNoBlankSquaresDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a one-square puzzle whose square is blank: nothing is filled, so every filling is
consistent, and only the no-blank-squares restriction rejects it. -/
example : CrosswordPuzzleConstructionFeasible (([[5]], 1, [[true]]) :
      CrosswordPuzzleConstructionInstance) ∧
    crosswordPuzzleConstructionNoBlankSquaresDec
      (bitEncode (([[5]], 1, [[true]]) : CrosswordPuzzleConstructionInstance)) = false := by
  have hw : ¬ WellFormed (([[5]], 1, [[true]]) : CrosswordPuzzleConstructionInstance) :=
    fun h => absurd (h.2 [true] (by simp) true (by simp)) (by decide)
  have hnf : ∀ r c, ¬ CrosswordPuzzleConstruction.Fillable
      (([[5]], 1, [[true]]) : CrosswordPuzzleConstructionInstance) r c := by
    intro r c
    rcases r with _ | r <;> rcases c with _ | c <;> simp [CrosswordPuzzleConstruction.Fillable]
  exact ⟨⟨fun _ _ => 5, fun r a b hab hall _ _ => absurd (hall a le_rfl hab) (hnf r a),
    fun c a b hab hall _ _ => absurd (hall a le_rfl hab) (hnf a c)⟩, by
    simp [crosswordPuzzleConstructionNoBlankSquaresDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : crosswordPuzzleConstructionNoBlankSquaresDec [true] = false := by
  have h : bitDecode (α := CrosswordPuzzleConstructionInstance) [true] = none := rfl
  simp [crosswordPuzzleConstructionNoBlankSquaresDec, h]

end MetaMathlibExt.Complexity.NPComplete.CrosswordPuzzleConstructionNoBlankSquares
