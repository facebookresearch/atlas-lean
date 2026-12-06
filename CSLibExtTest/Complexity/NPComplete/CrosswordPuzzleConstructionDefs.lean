/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CrosswordPuzzleConstructionDefs

namespace MetaMathlibExt.Complexity.NPComplete.CrosswordPuzzleConstruction

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CrosswordPuzzleConstructionInstance) :
    crosswordPuzzleConstructionDec (bitEncode i) = true ↔ WellFormed i ∧ CrosswordPuzzleConstructionFeasible i := by
  simp [crosswordPuzzleConstructionDec, bitDecode_bitEncode]

/-- The words of a one-square puzzle: `W`, side `1`, and one square to fill. -/
private abbrev one (W : List (List ℕ)) : CrosswordPuzzleConstructionInstance := (W, 1, [[false]])

/-- The only square to fill is `(0, 0)`; squares outside the matrix count as blanks. -/
private theorem one_fillable (W : List (List ℕ)) (r c : ℕ) :
    Fillable (one W) r c ↔ r = 0 ∧ c = 0 := by
  rcases r with _ | r <;> rcases c with _ | c <;> simp [Fillable]

/-- A maximal run of squares to fill in the one-square puzzle is the square `(0, 0)` alone. -/
private theorem one_run {a b : ℕ} (hab : a < b)
    (hall : ∀ c, a ≤ c → c < b → (a = 0 ∧ c = 0)) : a = 0 ∧ b = 1 := by
  have ha := (hall a le_rfl hab).2
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  have := (hall 1 (Nat.zero_le _) (by omega)).2
  omega

/-- The one-letter word `5` fills the square, across and down. -/
private theorem one_feasible : CrosswordPuzzleConstructionFeasible (one [[5]]) := by
  refine ⟨fun _ _ => 5, fun r a b hab hall _ _ => ?_, fun c a b hab hall _ _ => ?_⟩
  · have hr := ((one_fillable _ r a).1 (hall a le_rfl hab)).1
    obtain ⟨rfl, rfl⟩ := one_run hab fun c h1 h2 =>
      ⟨((one_fillable _ r a).1 (hall a le_rfl hab)).2, ((one_fillable _ r c).1 (hall c h1 h2)).2⟩
    simp
  · obtain ⟨rfl, rfl⟩ := one_run hab fun r h1 h2 =>
      ⟨((one_fillable _ a c).1 (hall a le_rfl hab)).1, ((one_fillable _ r c).1 (hall r h1 h2)).1⟩
    simp

/-- With only the two-letter word `56`, the one-square run spells no word. -/
private theorem two_not_feasible : ¬ CrosswordPuzzleConstructionFeasible (one [[5, 6]]) := by
  rintro ⟨f, hrow, -⟩
  have := hrow 0 0 1 (by decide) (fun c h1 h2 => (one_fillable _ 0 c).2 ⟨rfl, by omega⟩)
    (Or.inl rfl) (fun h => absurd ((one_fillable _ 0 1).1 h).2 (by decide))
  simp at this

/-- The decision problem accepts the one-square puzzle with the word `5`. -/
example : crosswordPuzzleConstructionDec (bitEncode (one [[5]])) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible⟩

/-- It rejects the one-square puzzle with only the word `56`, a well-formed instance. -/
example : WellFormed (one [[5, 6]]) ∧
    crosswordPuzzleConstructionDec (bitEncode (one [[5, 6]])) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [crosswordPuzzleConstructionDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a malformed feasible instance: the word list `5, 5` repeats a word, the filling
still works, and only well formedness rejects it. -/
example : CrosswordPuzzleConstructionFeasible (one [[5], [5]]) ∧
    crosswordPuzzleConstructionDec (bitEncode (one [[5], [5]])) = false := by
  have hw : ¬ WellFormed (one [[5], [5]]) := by unfold WellFormed; decide
  refine ⟨?_, by simp [crosswordPuzzleConstructionDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨f, hr, hc⟩ := one_feasible
  exact ⟨f, fun r a b h1 h2 h3 h4 => by simpa using hr r a b h1 h2 h3 h4,
    fun c a b h1 h2 h3 h4 => by simpa using hc c a b h1 h2 h3 h4⟩

/-- Malformed: a matrix row of the wrong length. -/
example : ¬ WellFormed (([[5]], 1, [[false, false]]) : CrosswordPuzzleConstructionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : crosswordPuzzleConstructionDec [true] = false := by
  have h : bitDecode (α := CrosswordPuzzleConstructionInstance) [true] = none := rfl
  simp [crosswordPuzzleConstructionDec, h]

end MetaMathlibExt.Complexity.NPComplete.CrosswordPuzzleConstruction
