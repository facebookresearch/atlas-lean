/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDatesDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- A unit task of size `2` released at `0` and two unit tasks of size `1` released at `r`;
bound `K`. -/
private abbrev threeTasks (r K : ℕ) : TwoProcessorTaskSizeReleaseDatesInstance :=
  ([(1, 2, 0), (1, 1, r), (1, 1, r)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorTaskSizeReleaseDatesInstance) :
    twoProcessorTaskSizeReleaseDatesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTaskSizeReleaseDatesFeasible i := by
  simp [twoProcessorTaskSizeReleaseDatesDec, bitDecode_bitEncode]

/-- The size-`2` task runs at time `0` and the two size-`1` tasks together at time `1`. -/
private theorem threeTasks_feasible :
    TwoProcessorTaskSizeReleaseDatesFeasible (threeTasks 1 2) := by
  have hl : ∀ j : Fin 3,
      (([(1, 2, 0), (1, 1, 1), (1, 1, 1)] : List (ℕ × ℕ × ℕ)).get j).1 = 1 := by
    decide
  refine ⟨fun j => if j.1 = 0 then 0 else 1, by decide, fun t => ?_⟩
  by_cases ht : t < 2
  · interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by have := hl j; dsimp only; split <;> omega]
    simp

/-- Released at `0` with bound `1`, all three tasks run at time `0`, with total size `4`. -/
private theorem threeTasks_infeasible :
    ¬ TwoProcessorTaskSizeReleaseDatesFeasible (threeTasks 0 1) := by
  rintro ⟨s, hrel, hcap⟩
  have hz : ∀ j, s j = 0 := by
    intro j
    have h := hrel j
    fin_cases j <;> simp at h ⊢ <;> omega
  have h0 := hcap 0
  simp only [hz] at h0
  revert h0
  decide

/-- A task cannot start before its release date: released at `1`, it misses the bound `1`. -/
example : ¬ TwoProcessorTaskSizeReleaseDatesFeasible ([(1, 1, 1)], 1) := by
  rintro ⟨s, hrel, -⟩
  have h := hrel ⟨0, by decide⟩
  change 1 ≤ s _ ∧ s _ + 1 ≤ 1 at h
  omega

/-- The decision problem accepts the encoding of `threeTasks 1 2`. -/
example : twoProcessorTaskSizeReleaseDatesDec (bitEncode (threeTasks 1 2)) = true := by
  have hw : WellFormed (threeTasks 1 2) := by unfold WellFormed; decide
  simp [twoProcessorTaskSizeReleaseDatesDec, bitDecode_bitEncode, hw, threeTasks_feasible]

/-- It rejects the encoding of the well-formed instance `threeTasks 0 1`. -/
example : WellFormed (threeTasks 0 1) ∧
    twoProcessorTaskSizeReleaseDatesDec (bitEncode (threeTasks 0 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorTaskSizeReleaseDatesDec, bitDecode_bitEncode, threeTasks_infeasible]

/-- Malformed but feasible: a task of size `0` takes no processor, and the decision problem
rejects it only through `WellFormed`. -/
example : TwoProcessorTaskSizeReleaseDatesFeasible ([(1, 0, 0)], 1) ∧
    twoProcessorTaskSizeReleaseDatesDec
      (bitEncode (([(1, 0, 0)], 1) : TwoProcessorTaskSizeReleaseDatesInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0, 0)], 1) : TwoProcessorTaskSizeReleaseDatesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, fun t => ?_⟩, ?_⟩
  · exact (Finset.sum_eq_zero fun j _ => by fin_cases j; rfl).trans_le (by decide)
  · simp [twoProcessorTaskSizeReleaseDatesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of size `3`. -/
example : ¬ WellFormed (([(1, 3, 0)], 1) : TwoProcessorTaskSizeReleaseDatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorTaskSizeReleaseDatesDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTaskSizeReleaseDatesInstance) [true] = none := rfl
  simp [twoProcessorTaskSizeReleaseDatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates
