/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two tasks released at `0` and `r`, slow time `2` and fast time `1`; slow cost `1`, fast cost
`3`, and the budget `B`. -/
private abbrev twoTasks (r B : ℕ) : FixedStartTwoMachineTypesCostInstance :=
  ([(0, 2, 1), (r, 2, 1)], 1, 3, B)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : FixedStartTwoMachineTypesCostInstance) :
    fixedStartTwoMachineTypesCostDec (bitEncode i) = true ↔
      WellFormed i ∧ FixedStartTwoMachineTypesCostFeasible i := by
  simp [fixedStartTwoMachineTypesCostDec, bitDecode_bitEncode]

/-- A task takes its slow time on a slow machine and its fast time on a fast one. -/
example : duration (ms := 1) (mf := 1) (twoTasks 0 2) 0 (.inl 0) = 2 ∧
    duration (ms := 1) (mf := 1) (twoTasks 0 2) 0 (.inr 0) = 1 := ⟨rfl, rfl⟩

/-- Two slow machines, one task on each: cost `2`. -/
private theorem twoTasks_feasible : FixedStartTwoMachineTypesCostFeasible (twoTasks 0 2) :=
  ⟨2, 0, fun j => .inl j, by decide, fun j k hjk h => absurd (Sum.inl.inj h) hjk⟩

/-- Both tasks start at `0`, so they need two machines, and budget `1` pays for one slow
machine at most. -/
private theorem twoTasks_infeasible :
    ¬ FixedStartTwoMachineTypesCostFeasible (twoTasks 0 1) := by
  rintro ⟨ms, mf, σ, hcost, hdis⟩
  change ms * 1 + mf * 3 ≤ 1 at hcost
  have hs : ms ≤ 1 := by omega
  have hf : mf = 0 := by omega
  have heq : σ 0 = σ 1 := by
    rcases h0 : σ 0 with a | a <;> rcases h1 : σ 1 with b | b
    · exact congrArg Sum.inl (Fin.ext (by have := a.2; have := b.2; omega))
    · exact absurd b.2 (by omega)
    · exact absurd a.2 (by omega)
    · exact absurd a.2 (by omega)
  have h := hdis 0 1 (by decide) heq
  revert h
  unfold release duration
  rcases σ 0 with a | a <;> rcases σ 1 with b | b <;> simp

/-- A fast machine shortens a task: tasks at `0` and `1` overlap on one slow machine but fit
one fast machine, at cost `3`. -/
example : FixedStartTwoMachineTypesCostFeasible (twoTasks 1 3) ∧
    ¬ (release (twoTasks 1 3) 0 + duration (ms := 1) (mf := 0) (twoTasks 1 3) 0 (.inl 0) ≤
      release (twoTasks 1 3) 1) :=
  ⟨⟨0, 1, fun _ => .inr 0, by decide, fun j k hjk _ => by
    fin_cases j <;> fin_cases k <;> simp_all [release, duration]⟩, by decide⟩

/-- The decision problem accepts the encoding of `twoTasks 0 2`. -/
example : fixedStartTwoMachineTypesCostDec (bitEncode (twoTasks 0 2)) = true := by
  have hw : WellFormed (twoTasks 0 2) := by unfold WellFormed; decide
  simp [fixedStartTwoMachineTypesCostDec, bitDecode_bitEncode, hw, twoTasks_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks 0 1`. -/
example : WellFormed (twoTasks 0 1) ∧
    fixedStartTwoMachineTypesCostDec (bitEncode (twoTasks 0 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [fixedStartTwoMachineTypesCostDec, bitDecode_bitEncode, twoTasks_infeasible]

/-- Malformed but feasible: equal machine costs `1` and `1` are not `Cˢ < Cᶠ`, yet two slow
machines fit the budget `2`; the decision problem rejects the instance only through
`WellFormed`. -/
example : FixedStartTwoMachineTypesCostFeasible ([(0, 2, 1), (0, 2, 1)], 1, 1, 2) ∧
    fixedStartTwoMachineTypesCostDec (bitEncode
      (([(0, 2, 1), (0, 2, 1)], 1, 1, 2) : FixedStartTwoMachineTypesCostInstance)) = false := by
  have hw : ¬ WellFormed
      (([(0, 2, 1), (0, 2, 1)], 1, 1, 2) : FixedStartTwoMachineTypesCostInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨2, 0, fun j => .inl j, by decide, fun j k hjk h => absurd (Sum.inl.inj h) hjk⟩,
    by simp [fixedStartTwoMachineTypesCostDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a fast time not below the slow time. -/
example : ¬ WellFormed (([(0, 2, 2)], 1, 3, 5) : FixedStartTwoMachineTypesCostInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : fixedStartTwoMachineTypesCostDec [true] = false := by
  have h : bitDecode (α := FixedStartTwoMachineTypesCostInstance) [true] = none := rfl
  simp [fixedStartTwoMachineTypesCostDec, h]

end MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost
