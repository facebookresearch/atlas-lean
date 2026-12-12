/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RobotFlowShopUnitWeightedTardinessInstance) :
    robotFlowShopUnitWeightedTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopUnitWeightedTardinessFeasible i := by
  simp [robotFlowShopUnitWeightedTardinessDec, bitDecode_bitEncode]

/-- Job `0` runs on `M₁` at `0`, is carried during `[1, 3)` and runs on `M₂` at `3`; job `1` runs
on `M₁` at `1`, waits for the robot, is carried during `[3, 5)` and runs on `M₂` at `5`. -/
private theorem two_feasible : RobotFlowShopUnitWeightedTardinessFeasible ([(2, 4, 1), (2, 6, 1)],
    0) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- The two jobs with that schedule are accepted. -/
example : robotFlowShopUnitWeightedTardinessDec
    (bitEncode (([(2, 4, 1), (2, 6, 1)], 0) : RobotFlowShopUnitWeightedTardinessInstance)) = true :=
    by
  simp [robotFlowShopUnitWeightedTardinessDec, bitDecode_bitEncode, two_feasible, WellFormed]

/-- Both transports start at `1` or later and the robot carries one job at a time, so one job
reaches `M₂` at `5` or later and completes after its due date: rejected. -/
example : robotFlowShopUnitWeightedTardinessDec
    (bitEncode (([(2, 4, 1), (2, 5, 1)], 0) : RobotFlowShopUnitWeightedTardinessInstance)) =
    false := by
  have hf : ¬ RobotFlowShopUnitWeightedTardinessFeasible ([(2, 4, 1), (2, 5, 1)], 0) := by
    rintro ⟨σ, ρ, ⟨-, hr, hd⟩, hc⟩
    have r0 := hr ⟨0, by decide⟩
    have r1 := hr ⟨1, by decide⟩
    have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    simp [transportTime] at r0 r1 d
    have t0 :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by decide⟩)).trans hc
    have t1 :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ ⟨1, by decide⟩)).trans hc
    simp [dueDate, weight] at t0 t1
    omega
  simp [robotFlowShopUnitWeightedTardinessDec, bitDecode_bitEncode, hf]

/-- A late job of weight `0` costs nothing: with weight `0` on job `1` the schedule above meets
`K = 0`. -/
example : RobotFlowShopUnitWeightedTardinessFeasible ([(2, 4, 1), (2, 5, 0)], 0) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- Two transports may not overlap: the robot schedule that carries both jobs during `[1, 3)`
and `[2, 4)` breaks the one-job-at-a-time condition. -/
example : ¬ IsUnitRobotFlowShopSchedule (n := 2) ![2, 2] ![![0, 1], ![3, 4]] ![1, 2] := by
  rintro ⟨-, -, hd⟩
  have := hd 0 1 (by decide)
  simp at this

/-- Every instance is well formed. -/
example (i : RobotFlowShopUnitWeightedTardinessInstance) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopUnitWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) [true] = none := rfl
  simp [robotFlowShopUnitWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness
