/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit tasks that both need processor `0`, each due at time `1`; bound `y`. -/
private abbrev twoTasks (y : ℕ × ℕ) : TwoProcessorFixedAllocationMaxLatenessInstance :=
  ([(1, [0], 1), (1, [0], 1)], y)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorFixedAllocationMaxLatenessInstance) :
    twoProcessorFixedAllocationMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorFixedAllocationMaxLatenessFeasible i := by
  simp [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode]

/-- Task `0` runs at time `0` and task `1` at time `1`: maximum lateness `1`. -/
private theorem twoTasks_one_feasible :
    TwoProcessorFixedAllocationMaxLatenessFeasible (twoTasks (1, 0)) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- Both tasks share processor `0`, so one finishes at time `2` and is late. -/
private theorem twoTasks_zero_infeasible :
    ¬ TwoProcessorFixedAllocationMaxLatenessFeasible (twoTasks (0, 0)) := by
  rintro ⟨s, hdis, hlate⟩
  have h := hdis ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide, by decide⟩
  have l0 := hlate ⟨0, by decide⟩
  have l1 := hlate ⟨1, by decide⟩
  change s _ + 1 ≤ s _ ∨ s _ + 1 ≤ s _ at h
  change s _ + 1 + 0 ≤ 1 + 0 at l0
  change s _ + 1 + 0 ≤ 1 + 0 at l1
  omega

/-- Tasks on different processors may overlap: both finish at time `1`, on time. -/
example : TwoProcessorFixedAllocationMaxLatenessFeasible ([(1, [0], 1), (1, [1], 1)], (0, 0)) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- A negative bound `y = 0 - 1` asks every task to finish a time unit before its due date. -/
example : TwoProcessorFixedAllocationMaxLatenessFeasible ([(1, [0], 2)], (0, 1)) ∧
    ¬ TwoProcessorFixedAllocationMaxLatenessFeasible ([(1, [0], 1)], (0, 1)) := by
  refine ⟨⟨fun _ => 0, by decide, by decide⟩, ?_⟩
  rintro ⟨s, -, hlate⟩
  have l := hlate ⟨0, by decide⟩
  change s _ + 1 + 1 ≤ 1 + 0 at l
  omega

/-- The decision problem accepts the encoding of `twoTasks (1, 0)`. -/
example : twoProcessorFixedAllocationMaxLatenessDec (bitEncode (twoTasks (1, 0))) = true := by
  have hw : WellFormed (twoTasks (1, 0)) := by unfold WellFormed; decide
  simp [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, hw,
    twoTasks_one_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks (0, 0)`. -/
example : WellFormed (twoTasks (0, 0)) ∧
    twoProcessorFixedAllocationMaxLatenessDec (bitEncode (twoTasks (0, 0))) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, twoTasks_zero_infeasible]

/-- Malformed but feasible: a task on processor `2` has an on-time schedule, and the decision
problem rejects it only through `WellFormed`. -/
example : TwoProcessorFixedAllocationMaxLatenessFeasible ([(1, [2], 1)], (0, 0)) ∧
    twoProcessorFixedAllocationMaxLatenessDec (bitEncode
      (([(1, [2], 1)], (0, 0)) : TwoProcessorFixedAllocationMaxLatenessInstance)) = false := by
  have hw : ¬ WellFormed
      (([(1, [2], 1)], (0, 0)) : TwoProcessorFixedAllocationMaxLatenessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide⟩, ?_⟩
  simp [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, hw]

/-- Malformed: no task (vacuously feasible), a zero processing time, an empty processor set, or
a repeated processor. -/
example : ¬ WellFormed (([], (0, 0)) : TwoProcessorFixedAllocationMaxLatenessInstance) ∧
    TwoProcessorFixedAllocationMaxLatenessFeasible ([], (0, 0)) ∧
    ¬ WellFormed (([(0, [0], 1)], (0, 0)) : TwoProcessorFixedAllocationMaxLatenessInstance) ∧
    ¬ WellFormed (([(1, [], 1)], (0, 0)) : TwoProcessorFixedAllocationMaxLatenessInstance) ∧
    ¬ WellFormed (([(1, [0, 0], 1)], (0, 0)) : TwoProcessorFixedAllocationMaxLatenessInstance) := by
  refine ⟨by unfold WellFormed; decide, ⟨fun _ => 0, by decide, by decide⟩, ?_, ?_, ?_⟩ <;>
    (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorFixedAllocationMaxLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFixedAllocationMaxLatenessInstance) [true] = none := rfl
  simp [twoProcessorFixedAllocationMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness
