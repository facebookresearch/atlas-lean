/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : ThreeDedicatedProcessorSchedulingInstance) :
    threeDedicatedProcessorSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeDedicatedProcessorSchedulingFeasible i := by
  simp [threeDedicatedProcessorSchedulingDec, bitDecode_bitEncode]

/-- A unit task on processor `0` and a unit task on processors `0` and `1`; bound `K`. -/
private abbrev shared (K : ℕ) : ThreeDedicatedProcessorSchedulingInstance :=
  ([(1, [0]), (1, [0, 1])], K)

/-- The tasks run one after the other on `[0, 1)` and `[1, 2)`. -/
private theorem shared_two_feasible : ThreeDedicatedProcessorSchedulingFeasible (shared 2) :=
  ⟨fun j => j, by decide, by decide⟩

/-- Makespan `1` needs both tasks at time `0`, but they share processor `0`. -/
private theorem shared_one_infeasible : ¬ ThreeDedicatedProcessorSchedulingFeasible (shared 1) := by
  rintro ⟨s, hK, hdis⟩
  have h0 : s ⟨0, by decide⟩ + 1 ≤ 1 := hK ⟨0, by decide⟩
  have h1 : s ⟨1, by decide⟩ + 1 ≤ 1 := hK ⟨1, by decide⟩
  have hd := hdis ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by simp, by simp⟩
  change s ⟨0, by decide⟩ + 1 ≤ s ⟨1, by decide⟩ ∨ s ⟨1, by decide⟩ + 1 ≤ s ⟨0, by decide⟩ at hd
  omega

/-- The decision problem accepts the encoding of `shared 2`. -/
example : threeDedicatedProcessorSchedulingDec (bitEncode (shared 2)) = true := by
  have hw : WellFormed (shared 2) := by unfold WellFormed; decide
  simp [threeDedicatedProcessorSchedulingDec, bitDecode_bitEncode, hw, shared_two_feasible]

/-- It rejects the encoding of the well-formed instance `shared 1`. -/
example : WellFormed (shared 1) ∧
    threeDedicatedProcessorSchedulingDec (bitEncode (shared 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [threeDedicatedProcessorSchedulingDec, bitDecode_bitEncode, shared_one_infeasible]

/-- Tasks with disjoint processor sets may run at the same time. -/
example : ThreeDedicatedProcessorSchedulingFeasible ([(1, [0]), (1, [1, 2])], 1) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- Malformed: processor `3` is not one of the three processors. The feasibility predicate
alone accepts the instance, so `WellFormed` is what rejects it. -/
example : ThreeDedicatedProcessorSchedulingFeasible ([(1, [3])], 1) ∧
    ¬ WellFormed (([(1, [3])], 1) : ThreeDedicatedProcessorSchedulingInstance) ∧
    threeDedicatedProcessorSchedulingDec
      (bitEncode (([(1, [3])], 1) : ThreeDedicatedProcessorSchedulingInstance)) = false := by
  have hw : ¬ WellFormed (([(1, [3])], 1) : ThreeDedicatedProcessorSchedulingInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide⟩, hw, ?_⟩
  simp [threeDedicatedProcessorSchedulingDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`, a task with no processor, a repeated processor, and
`K = 0`. -/
example : ¬ WellFormed (([(0, [0])], 1) : ThreeDedicatedProcessorSchedulingInstance) ∧
    ¬ WellFormed (([(1, [])], 1) : ThreeDedicatedProcessorSchedulingInstance) ∧
    ¬ WellFormed (([(1, [0, 0])], 1) : ThreeDedicatedProcessorSchedulingInstance) ∧
    ¬ WellFormed (([(1, [0])], 0) : ThreeDedicatedProcessorSchedulingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeDedicatedProcessorSchedulingDec [true] = false := by
  have h : bitDecode (α := ThreeDedicatedProcessorSchedulingInstance) [true] = none := rfl
  simp [threeDedicatedProcessorSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
