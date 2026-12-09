/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TwoProcessorTaskSizeTotalCompletion (TwoProcessorTaskSizeTotalCompletionInstance
  FitsOnTwoProcessors)

/-- Two unit tasks of size `2` with weights `2` and `1`; bound `K`. -/
private abbrev twoTasks (K : ℕ) : TwoProcessorTaskSizeWeightedCompletionInstance :=
  (([(1, 2), (1, 2)], K), [2, 1])

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorTaskSizeWeightedCompletionInstance) :
    twoProcessorTaskSizeWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTaskSizeWeightedCompletionFeasible i := by
  simp [twoProcessorTaskSizeWeightedCompletionDec, bitDecode_bitEncode]

/-- A missing weight reads as `0` (`List.getD`). -/
example : weight (([(1, 1)], 5), []) ⟨0, by decide⟩ = 0 := rfl

/-- The two size-`2` tasks run one after the other, task `j` at time `j`. -/
private theorem twoTasks_fit : FitsOnTwoProcessors [(1, 2), (1, 2)] fun j => j.1 := by
  have hl : ∀ j : Fin 2, (([(1, 2), (1, 2)] : List (ℕ × ℕ)).get j).1 = 1 := by decide
  intro t
  by_cases ht : t < 2
  · interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by
      have := hl j; have hj : j.1 < 2 := j.2; dsimp only; omega]
    simp

/-- The heavier task first: weighted completion `2 · 1 + 1 · 2 = 4`. -/
private theorem twoTasks_four_feasible :
    TwoProcessorTaskSizeWeightedCompletionFeasible (twoTasks 4) :=
  ⟨fun j => j.1, twoTasks_fit, by decide⟩

/-- The bound `3` forces both tasks to start at time `0`, which overloads the two processors. -/
private theorem twoTasks_three_infeasible :
    ¬ TwoProcessorTaskSizeWeightedCompletionFeasible (twoTasks 3) := by
  rintro ⟨s, hfit, hsum⟩
  have hz : ∀ j, s j = 0 := by
    change ∑ j : Fin 2, weight (twoTasks 3) j * (s j + 1) ≤ 3 at hsum
    rw [Fin.sum_univ_two] at hsum
    change 2 * (s 0 + 1) + 1 * (s 1 + 1) ≤ 3 at hsum
    intro j
    fin_cases j <;> simp <;> omega
  have h0 := hfit 0
  simp only [hz] at h0
  revert h0
  decide

/-- Order matters: with the lighter task first the same tasks cost `5`. -/
example : ∑ j : Fin 2, weight (twoTasks 5) j * ((fun j : Fin 2 => 1 - j.1) j + 1) = 5 := by
  decide

/-- The decision problem accepts the encoding of `twoTasks 4`. -/
example : twoProcessorTaskSizeWeightedCompletionDec (bitEncode (twoTasks 4)) = true := by
  have hw : WellFormed (twoTasks 4) := by
    unfold WellFormed TwoProcessorTaskSizeTotalCompletion.WellFormed; decide
  simp [twoProcessorTaskSizeWeightedCompletionDec, bitDecode_bitEncode, hw,
    twoTasks_four_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks 3`. -/
example : WellFormed (twoTasks 3) ∧
    twoProcessorTaskSizeWeightedCompletionDec (bitEncode (twoTasks 3)) = false := by
  refine ⟨by unfold WellFormed TwoProcessorTaskSizeTotalCompletion.WellFormed; decide, ?_⟩
  simp [twoProcessorTaskSizeWeightedCompletionDec, bitDecode_bitEncode,
    twoTasks_three_infeasible]

/-- Malformed but feasible: with no weights listed every task weighs `0`, so the bound `0`
holds, and the decision problem rejects it only through `WellFormed`. -/
example : TwoProcessorTaskSizeWeightedCompletionFeasible (([(1, 2), (1, 2)], 0), []) ∧
    twoProcessorTaskSizeWeightedCompletionDec (bitEncode
      ((([(1, 2), (1, 2)], 0), []) : TwoProcessorTaskSizeWeightedCompletionInstance)) = false := by
  have hw : ¬ WellFormed
      ((([(1, 2), (1, 2)], 0), []) : TwoProcessorTaskSizeWeightedCompletionInstance) := by
    unfold WellFormed TwoProcessorTaskSizeTotalCompletion.WellFormed; decide
  refine ⟨⟨fun j => j.1, twoTasks_fit, by decide⟩, ?_⟩
  simp [twoProcessorTaskSizeWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of size `3`. -/
example :
    ¬ WellFormed ((([(1, 3)], 5), [1]) : TwoProcessorTaskSizeWeightedCompletionInstance) := by
  unfold WellFormed TwoProcessorTaskSizeTotalCompletion.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorTaskSizeWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTaskSizeWeightedCompletionInstance) [true] = none := rfl
  simp [twoProcessorTaskSizeWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
