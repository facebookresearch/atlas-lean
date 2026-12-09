/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit tasks of size `2`; bound `K`. -/
private abbrev twoTasks (K : ℕ) : TwoProcessorTaskSizeTotalCompletionInstance :=
  ([(1, 2), (1, 2)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorTaskSizeTotalCompletionInstance) :
    twoProcessorTaskSizeTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTaskSizeTotalCompletionFeasible i := by
  simp [twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode]

/-- Task `j` starts at time `j`: each time holds one size-`2` task, and the completion times
sum to `1 + 2 = 3`. -/
private theorem twoTasks_three_feasible :
    TwoProcessorTaskSizeTotalCompletionFeasible (twoTasks 3) := by
  have hl : ∀ j : Fin 2, (([(1, 2), (1, 2)] : List (ℕ × ℕ)).get j).1 = 1 := by decide
  refine ⟨fun j => j.1, fun t => ?_, by decide⟩
  by_cases ht : t < 2
  · interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by
      have := hl j; have hj : j.1 < 2 := j.2; dsimp only; omega]
    simp

/-- Total completion time `2` needs both size-`2` tasks at time `0`, four processors' worth. -/
private theorem twoTasks_two_infeasible :
    ¬ TwoProcessorTaskSizeTotalCompletionFeasible (twoTasks 2) := by
  rintro ⟨s, hfit, hsum⟩
  have hz : ∀ j, s j = 0 := by
    change ∑ j : Fin 2, (s j + 1) ≤ 2 at hsum
    rw [Fin.sum_univ_two] at hsum
    intro j
    fin_cases j <;> simp <;> omega
  have h0 := hfit 0
  simp only [hz] at h0
  revert h0
  decide

/-- Two size-`1` tasks share the two processors at the same time. -/
example : TwoProcessorTaskSizeTotalCompletionFeasible ([(1, 1), (1, 1)], 2) := by
  refine ⟨fun _ => 0, fun t => ?_, by decide⟩
  by_cases ht : t < 1
  · interval_cases t; decide
  · rw [Finset.filter_false_of_mem fun j _ => by fin_cases j <;> simp <;> omega]
    simp

/-- The decision problem accepts the encoding of `twoTasks 3`. -/
example : twoProcessorTaskSizeTotalCompletionDec (bitEncode (twoTasks 3)) = true := by
  have hw : WellFormed (twoTasks 3) := by unfold WellFormed; decide
  simp [twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode, hw, twoTasks_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks 2`. -/
example : WellFormed (twoTasks 2) ∧
    twoProcessorTaskSizeTotalCompletionDec (bitEncode (twoTasks 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode, twoTasks_two_infeasible]

/-- Malformed but feasible: a task of size `0` takes no processor, and the decision problem
rejects it only through `WellFormed`. -/
example : TwoProcessorTaskSizeTotalCompletionFeasible ([(1, 0)], 1) ∧
    twoProcessorTaskSizeTotalCompletionDec
      (bitEncode (([(1, 0)], 1) : TwoProcessorTaskSizeTotalCompletionInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0)], 1) : TwoProcessorTaskSizeTotalCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun t => ?_, by decide⟩, ?_⟩
  · exact (Finset.sum_eq_zero fun j _ => by fin_cases j; rfl).trans_le (by decide)
  · simp [twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of size `3`. -/
example : ¬ WellFormed (([(1, 3)], 5) : TwoProcessorTaskSizeTotalCompletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorTaskSizeTotalCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) [true] = none := rfl
  simp [twoProcessorTaskSizeTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion
