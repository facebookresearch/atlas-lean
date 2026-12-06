/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonogramDefs

namespace MetaMathlibExt.Complexity.NPComplete.Nonogram

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : NonogramInstance) :
    nonogramDec (bitEncode i) = true ↔
      NonogramFeasible i := by
  simp [nonogramDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := NonogramInstance

/-- The run lengths of a row, read from left to right: `1101` has runs `2, 1`; a row without a
filled cell has none. -/
example : Runs [true, true, false, true] = [2, 1] ∧ Runs [false, false] = [] ∧ Runs [] = [] ∧
    Runs [false, true, true, true, false] = [3] := by decide

/-- One step of the right fold: a filled cell extends the current run; an empty one closes it. -/
example : RunsStep true (2, [5]) = (3, [5]) ∧ RunsStep false (2, [5]) = (0, [2, 5]) ∧
    RunsStep false (0, [5]) = (0, [5]) := by decide

/-- One row and one column, both with clue `1`. -/
private abbrev yes : NonogramInstance := ([[1]], [[1]])

/-- One row with clue `1` and one column with no runs. -/
private abbrev no : NonogramInstance := ([[1]], [[]])

/-- The single filled cell solves `yes`. -/
private theorem yes_feasible : NonogramFeasible yes :=
  ⟨[[true]], rfl, by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : nonogramDec (bitEncode yes) = true := (dec_bitEncode _).2 yes_feasible

/-- The single cell is filled for the row clue and empty for the column clue. -/
private theorem no_infeasible : ¬ NonogramFeasible no := by
  rintro ⟨pic, hlen, hrows, hr, hc⟩
  match pic, hlen with
  | [row], _ =>
    have hl := hrows row (by simp)
    match row, hl with
    | [b], _ =>
      have h1 := hr 0 (by decide)
      have h2 := hc 0 (by decide)
      cases b <;> revert h1 h2 <;> decide

/-- It rejects `no`. -/
example : nonogramDec (bitEncode no) = false := by
  simp [nonogramDec, bitDecode_bitEncode, no_infeasible]

/-- A clue `0` is never a run length, so a clue `[0]` cannot be met. -/
example : ¬ NonogramFeasible (([[0]], [[]]) : Inst) := by
  rintro ⟨pic, hlen, hrows, hr, -⟩
  match pic, hlen with
  | [row], _ =>
    have hl := hrows row (by simp)
    match row, hl with
    | [b], _ =>
      have h1 := hr 0 (by decide)
      cases b <;> revert h1 <;> decide

/-- The empty instance has the empty picture; there is no well-formedness condition. -/
example : nonogramDec (bitEncode (([], []) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨[], rfl, by simp, by simp, by simp⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonogramDec [true] = false := by
  have h : bitDecode (α := NonogramInstance) [true] = none := rfl
  simp [nonogramDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nonogram
