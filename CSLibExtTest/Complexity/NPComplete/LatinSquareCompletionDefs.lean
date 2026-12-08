/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LatinSquareCompletionInstance) :
    latinSquareCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ LatinSquareCompletionFeasible i := by
  simp [latinSquareCompletionDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := LatinSquareCompletionInstance

/-- A `2 × 2` grid with one given entry `1`. -/
private abbrev yes : LatinSquareCompletionInstance := (2, [[1, 0], [0, 0]])

/-- A `2 × 2` grid whose first row repeats `1`. -/
private abbrev no : LatinSquareCompletionInstance := (2, [[1, 1], [0, 0]])

/-- `[[1, 2], [2, 1]]` completes `yes`. -/
private theorem yes_feasible : LatinSquareCompletionFeasible yes :=
  ⟨[[1, 2], [2, 1]], rfl, by decide, by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : latinSquareCompletionDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- A completion keeps both given `1`s of the first row, which is then no permutation of `1, 2`. -/
private theorem no_infeasible : ¬ LatinSquareCompletionFeasible no := by
  rintro ⟨comp, -, -, hagree, hrow, -⟩
  have h0 := hagree 0 (by decide) 0 (by decide)
  have h1 := hagree 0 (by decide) 1 (by decide)
  have hp := hrow 0 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  generalize comp.getD 0 [] = row at h0 h1 hp
  have hl := hp.length_eq
  match row, hl with
  | [a, b], _ =>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact absurd hp (by decide)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ latinSquareCompletionDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [latinSquareCompletionDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A ragged grid: missing entries read as the blank `0`, so `[[1]]` with `n = 2` is completable,
but it has one row of length `1` and is malformed. -/
example : LatinSquareCompletionFeasible ((2, [[1]]) : Inst) ∧
    latinSquareCompletionDec (bitEncode ((2, [[1]]) : Inst)) = false := by
  have hw : ¬ WellFormed ((2, [[1]]) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨[[1, 2], [2, 1]], rfl, by decide, by decide, by decide, by decide⟩,
    by simp [latinSquareCompletionDec, bitDecode_bitEncode, hw]⟩

/-- An entry above `n`, or the size `0`, is malformed. -/
example : ¬ WellFormed ((1, [[2]]) : Inst) ∧ ¬ WellFormed ((0, []) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : latinSquareCompletionDec [true] = false := by
  have h : bitDecode (α := LatinSquareCompletionInstance) [true] = none := rfl
  simp [latinSquareCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion
