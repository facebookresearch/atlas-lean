/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

open SequencingToMinimizeWeightedTardiness (SequencingToMinimizeWeightedTardinessInstance Task
  taskLength weight deadline IsOneProcessorSchedule WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit tasks of weight `1` with deadline `d`; bound `K`. -/
private abbrev twoTasks (d K : ℕ) : SequencingToMinimizeWeightedTardinessInstance :=
  ([(1, 1, d), (1, 1, d)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingToMinimizeWeightedTardinessInstance) :
    deadlineWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ DeadlineWeightedCompletionFeasible i := by
  simp [deadlineWeightedCompletionDec, bitDecode_bitEncode]

/-- Tasks at times `0` and `1` meet the deadline `2` with weighted completion `1 + 2 = 3`. -/
private theorem twoTasks_feasible : DeadlineWeightedCompletionFeasible (twoTasks 2 3) :=
  ⟨fun t => t.1, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩

/-- With deadline `1` both tasks would start at time `0`, which a one-to-one schedule
forbids, whatever the bound. -/
private theorem twoTasks_deadline_infeasible :
    ¬ DeadlineWeightedCompletionFeasible (twoTasks 1 9) := by
  rintro ⟨σ, ⟨hinj, -⟩, hd, -⟩
  have a := hd 0
  have b := hd 1
  change σ 0 + 1 ≤ 1 at a
  change σ 1 + 1 ≤ 1 at b
  exact absurd (hinj (a₁ := 0) (a₂ := 1) (by omega)) (by decide)

/-- The bound binds too: the deadline `2` holds, but completions `1` and `2` exceed `2`. -/
example : ¬ DeadlineWeightedCompletionFeasible (twoTasks 2 2) := by
  rintro ⟨σ, ⟨hinj, -⟩, -, hsum⟩
  change ∑ t : Fin 2, (σ t + taskLength (twoTasks 2 2) t) * weight (twoTasks 2 2) t ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change (σ 0 + 1) * 1 + (σ 1 + 1) * 1 ≤ 2 at hsum
  exact absurd (hinj (a₁ := 0) (a₂ := 1) (by omega)) (by decide)

/-- The decision problem accepts the encoding of `twoTasks 2 3`. -/
example : deadlineWeightedCompletionDec (bitEncode (twoTasks 2 3)) = true := by
  have hw : WellFormed (twoTasks 2 3) := by
    unfold SequencingToMinimizeWeightedTardiness.WellFormed; decide
  simp [deadlineWeightedCompletionDec, bitDecode_bitEncode, hw, twoTasks_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks 1 9`. -/
example : WellFormed (twoTasks 1 9) ∧
    deadlineWeightedCompletionDec (bitEncode (twoTasks 1 9)) = false := by
  refine ⟨by unfold SequencingToMinimizeWeightedTardiness.WellFormed; decide, ?_⟩
  simp [deadlineWeightedCompletionDec, bitDecode_bitEncode, twoTasks_deadline_infeasible]

/-- Malformed but feasible: a task of weight `0` costs nothing and meets its deadline, and the
decision problem rejects the instance only through `WellFormed`. -/
example : DeadlineWeightedCompletionFeasible ([(1, 0, 1)], 1) ∧
    deadlineWeightedCompletionDec
      (bitEncode (([(1, 0, 1)], 1) : SequencingToMinimizeWeightedTardinessInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0, 1)], 1) : SequencingToMinimizeWeightedTardinessInstance) := by
    unfold SequencingToMinimizeWeightedTardiness.WellFormed; decide
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, ?_⟩
  simp [deadlineWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`, a deadline `0`, or the bound `0`. -/
example : ¬ WellFormed (([(0, 1, 1)], 1) : SequencingToMinimizeWeightedTardinessInstance) ∧
    ¬ WellFormed (([(1, 1, 0)], 1) : SequencingToMinimizeWeightedTardinessInstance) ∧
    ¬ WellFormed (([(1, 1, 1)], 0) : SequencingToMinimizeWeightedTardinessInstance) := by
  unfold SequencingToMinimizeWeightedTardiness.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : deadlineWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := SequencingToMinimizeWeightedTardinessInstance) [true] = none := rfl
  simp [deadlineWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion
