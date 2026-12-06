/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SudokuDefs

namespace MetaMathlibExt.Complexity.NPComplete.Sudoku

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SudokuInstance) :
    sudokuDec (bitEncode i) = true ↔ WellFormed i ∧ SudokuFeasible i := by
  simp [sudokuDec, bitDecode_bitEncode]

/-- The blank `1 × 1` grid (block size `1`) completes to `[[1]]`. -/
example : sudokuDec (bitEncode ((1, [[0]]) : SudokuInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [[1]], rfl, by simp, by decide, by decide,
    by decide, by decide⟩

/-- The `4 × 4` grid whose first row starts `1 1`. -/
private abbrev clash : SudokuInstance :=
  (2, [[1, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])

/-- A completion keeps both given `1`s of the first row, but the first row of a completion lists
`1, 2, 3, 4` once each. -/
private theorem clash_infeasible : ¬ SudokuFeasible clash := by
  rintro ⟨C, -, -, hag, hrowp, -, -⟩
  have h0 : (C.getD 0 []).getD 0 0 = 1 := by
    rcases hag 0 (by decide) 0 (by decide) with h | h
    · exact absurd h (by decide)
    · exact h.symm
  have h1 : (C.getD 0 []).getD 1 0 = 1 := by
    rcases hag 0 (by decide) 1 (by decide) with h | h
    · exact absurd h (by decide)
    · exact h.symm
  have hr0 : (C.getD 0 []).Perm [1, 2, 3, 4] := hrowp 0 (by decide)
  generalize C.getD 0 [] = row at h0 h1 hr0
  have hl := hr0.length_eq
  rcases row with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hl
  change a = 1 at h0
  change b = 1 at h1
  subst h0 h1
  exact absurd (hr0.nodup_iff.2 (by decide)) (by simp)

/-- The decision problem rejects the clash, a well-formed instance (well-formedness does not
check rows for repeats). -/
example : WellFormed clash ∧ sudokuDec (bitEncode clash) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases hd : sudokuDec (bitEncode clash)
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 clash_infeasible

/-- Blocks count: `[[1, 2, 3, 4], [3, 4, 1, 2], [2, 1, 4, 3], [4, 3, 2, 1]]` is a Latin square
whose top-left block is `1 2 3 4`, while `[[1, 2, 3, 4], [2, 1, 4, 3], [3, 4, 1, 2],
[4, 3, 2, 1]]`, also Latin, has the top-left block `1 2 2 1`. -/
example : ((List.range 4).map fun t =>
      ([[1, 2, 3, 4], [3, 4, 1, 2], [2, 1, 4, 3], [4, 3, 2, 1]].getD (t / 2) []).getD
        (t % 2) 0).Perm [1, 2, 3, 4] ∧
    ¬ ((List.range 4).map fun t =>
      ([[1, 2, 3, 4], [2, 1, 4, 3], [3, 4, 1, 2], [4, 3, 2, 1]].getD (t / 2) []).getD
        (t % 2) 0).Perm [1, 2, 3, 4] := by decide

/-- Malformed: the empty grid for block size `1`. Missing cells read as `0` (`getD`), so `[[1]]`
completes it and the feasibility predicate alone accepts the instance; `WellFormed` rejects the
missing row. -/
example : SudokuFeasible ((1, []) : SudokuInstance) ∧
    sudokuDec (bitEncode ((1, []) : SudokuInstance)) = false := by
  refine ⟨⟨[[1]], rfl, by simp, by decide, by decide, by decide, by decide⟩, ?_⟩
  cases hd : sudokuDec (bitEncode ((1, []) : SudokuInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).1 (by unfold WellFormed; decide)

/-- Malformed: an entry `2` above `n² = 1`, and block size `0`. -/
example : ¬ WellFormed ((1, [[2]]) : SudokuInstance) ∧ ¬ WellFormed ((0, []) : SudokuInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sudokuDec [true] = false := by
  have h : bitDecode (α := SudokuInstance) [true] = none := rfl
  simp [sudokuDec, h]

end MetaMathlibExt.Complexity.NPComplete.Sudoku
