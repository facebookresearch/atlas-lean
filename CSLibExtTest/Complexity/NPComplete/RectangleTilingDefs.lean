/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectangleTilingDefs

namespace MetaMathlibExt.Complexity.NPComplete.RectangleTiling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RectangleTilingInstance) :
    rectangleTilingDec (bitEncode i) = true ↔ WellFormed i ∧ RectangleTilingFeasible i := by
  simp [rectangleTilingDec, bitDecode_bitEncode]

/-- The `1 × 1` array with entry `w`, one rectangle, bound `K`. -/
private abbrev cell (w K : ℕ) : RectangleTilingInstance := ([[w]], 1, K)

/-- The one rectangle covering the single cell has weight `1 ≤ 1`. -/
example : rectangleTilingDec (bitEncode (cell 1 1)) = true := by
  apply (dec_bitEncode _).2
  refine ⟨by unfold WellFormed; decide, fun _ => 0, fun j => ⟨0, 0, 0, 0, ?_⟩, by decide⟩
  revert j
  decide

/-- With one rectangle every cell lies in it, so its weight is the entry `2 > 1`. -/
private theorem cell_infeasible : ¬ RectangleTilingFeasible (cell 2 1) := by
  rintro ⟨g, -, hw⟩
  have h := hw 0
  rw [Finset.filter_true_of_mem fun x _ => Subsingleton.elim (g x) 0] at h
  revert h
  decide

/-- The decision problem rejects `cell 2 1`, a well-formed instance. -/
example : WellFormed (cell 2 1) ∧ rectangleTilingDec (bitEncode (cell 2 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases hd : rectangleTilingDec (bitEncode (cell 2 1))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 cell_infeasible

/-- Two rectangles, the two rows of `[[2, 2], [2, 2]]`, weigh `4` each, within the bound `4`. -/
example : RectangleTilingFeasible (([[2, 2], [2, 2]], 2, 4) : RectangleTilingInstance) := by
  refine ⟨fun x => ⟨x.1, x.1.isLt⟩, fun j => ⟨j, j, 0, 1, ?_⟩, by decide⟩
  revert j
  decide

/-- The side is the number of rows: `entry` reads cells inside the `side × side` square only. -/
example : side (([[1, 2]], 1, 1) : RectangleTilingInstance) = 1 ∧
    entry (([[1, 2]], 1, 1) : RectangleTilingInstance) (0, 0) = 1 := by decide

/-- Malformed: the ragged array `[[1, 2]]` (one row of two). Only the cell `(0, 0)` lies in the
`1 × 1` square, so the feasibility predicate alone accepts it with bound `1`; `WellFormed`
rejects it. -/
example : RectangleTilingFeasible (([[1, 2]], 1, 1) : RectangleTilingInstance) ∧
    rectangleTilingDec (bitEncode (([[1, 2]], 1, 1) : RectangleTilingInstance)) = false := by
  refine ⟨⟨fun _ => 0, fun j => ⟨0, 0, 0, 0, ?_⟩, by decide⟩, ?_⟩
  · revert j
    decide
  · cases hd : rectangleTilingDec (bitEncode (([[1, 2]], 1, 1) : RectangleTilingInstance))
    · rfl
    · exact absurd ((dec_bitEncode _).1 hd).1 (by unfold WellFormed; decide)

/-- Malformed: no rectangles, and the bound `0`. -/
example : ¬ WellFormed (([[1]], 0, 1) : RectangleTilingInstance) ∧
    ¬ WellFormed (([[0]], 1, 0) : RectangleTilingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : rectangleTilingDec [true] = false := by
  have h : bitDecode (α := RectangleTilingInstance) [true] = none := rfl
  simp [rectangleTilingDec, h]

end MetaMathlibExt.Complexity.NPComplete.RectangleTiling
