/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeightDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight

open WeightedTardyJobs (WeightedTardyJobsInstance WeightedTardy)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ConstrainedSequencingInstance) :
    constrainedSequencingDec (bitEncode i) = true ↔
      WellFormed i ∧ ConstrainedSequencingFeasible i := by
  simp [constrainedSequencingDec, bitDecode_bitEncode]

/-- Two unit-length tasks with deadline `1`, of weights `5` and `7`, the bound `K = 5`, and
`S = {1}`, `J = 1`. -/
private def yesInstance : ConstrainedSequencingInstance := (([(1, 1, 5), (1, 1, 7)], 5), [1], 1)

/-- The same tasks with `K = 6`, `S = {0}` and `J = 1`. -/
private def noInstance : ConstrainedSequencingInstance := (([(1, 1, 5), (1, 1, 7)], 6), [0], 1)

/-- One step adds the task's length to the elapsed time and counts it when it is in `S` and
meets its deadline; a missing task reads as `(0, 0, 0)`. -/
example : onTimeStep [(1, 1, 5), (1, 1, 7)] [1] (0, 0) 1 = (1, 1) ∧
    onTimeStep [(1, 1, 5), (1, 1, 7)] [1] (1, 1) 0 = (2, 1) ∧
    onTimeStep [(1, 1, 5)] [3] (4, 0) 3 = (4, 0) := by
  decide

/-- Running task `1` first completes the one task of `S` by its deadline; in index order it is
late. -/
example : onTimeInS [(1, 1, 5), (1, 1, 7)] [1] [1, 0] = 1 ∧
    onTimeInS [(1, 1, 5), (1, 1, 7)] [1] [0, 1] = 0 := by
  decide

/-- Running task `1` first meets its deadline, and task `0`, of weight `5`, is the only tardy
task. -/
example : constrainedSequencingDec (bitEncode yesInstance) = true := by
  have hw : WellFormed yesInstance := by unfold yesInstance WellFormed; decide
  have hf : ConstrainedSequencingFeasible yesInstance :=
    ⟨[1, 0], by decide, by decide, by decide⟩
  simp [constrainedSequencingDec, bitDecode_bitEncode, hw, hf]

/-- Task `0` meets its deadline only when it runs first, and then task `1`, of weight `7 > 6`,
is tardy; the bound `K = 6` alone allows running task `1` first. -/
example : WellFormed noInstance ∧ constrainedSequencingDec (bitEncode noInstance) = false := by
  refine ⟨by unfold noInstance WellFormed; decide, ?_⟩
  have hf : ¬ ConstrainedSequencingFeasible noInstance := by
    rintro ⟨order, hp, hw, hs⟩
    have hlen : order.length = 2 := by simpa [noInstance] using hp.length_eq
    rcases order with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hlen
    have ha : a ∈ List.range 2 := hp.subset (by simp)
    have hb : b ∈ List.range 2 := hp.subset (by simp)
    have hab : [a, b].Nodup := hp.nodup_iff.2 List.nodup_range
    simp only [List.mem_range, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at ha hb hab
    rcases (by omega : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert hw hs <;> decide
  simp [constrainedSequencingDec, bitDecode_bitEncode, hf]

/-- The unconstrained bound is met: running task `1` first leaves only task `0` tardy. -/
example : WeightedTardy [(1, 1, 5), (1, 1, 7)] [1, 0] ≤ 6 := by decide

/-- An order must be a permutation of the task indices. -/
example : ¬ (List.Perm [1, 1] (List.range 2)) := by decide

/-- Malformed but feasible: the bound `K = 0` is met when no task is tardy, yet it is not
positive, and the decision problem rejects the instance only through `WellFormed`. -/
example : ConstrainedSequencingFeasible (([(1, 1, 5)], 0), [0], 1) ∧
    constrainedSequencingDec
      (bitEncode ((([(1, 1, 5)], 0), [0], 1) : ConstrainedSequencingInstance)) = false := by
  have hw : ¬ WellFormed ((([(1, 1, 5)], 0), [0], 1) : ConstrainedSequencingInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨[0], by decide, by decide, by decide⟩, ?_⟩
  simp [constrainedSequencingDec, bitDecode_bitEncode, hw]

/-- Malformed: an element of `S` that is not a task index, `J = 0`, or a task of length `0`. -/
example :
    ¬ WellFormed ((([(1, 1, 5), (1, 1, 7)], 5), [2], 1) : ConstrainedSequencingInstance) ∧
    ¬ WellFormed ((([(1, 1, 5), (1, 1, 7)], 5), [1], 0) : ConstrainedSequencingInstance) ∧
    ¬ WellFormed ((([(0, 1, 5)], 5), [], 1) : ConstrainedSequencingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : constrainedSequencingDec [true] = false := by
  have h : bitDecode (α := ConstrainedSequencingInstance) [true] = none := rfl
  simp [constrainedSequencingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight
