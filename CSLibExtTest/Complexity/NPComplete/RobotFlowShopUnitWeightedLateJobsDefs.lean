/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

open RobotFlowShopUnitWeightedTardiness
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RobotFlowShopUnitWeightedTardinessInstance) :
    robotFlowShopUnitWeightedLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopUnitWeightedLateJobsFeasible i := by
  simp [robotFlowShopUnitWeightedLateJobsDec, bitDecode_bitEncode]

/-- Job `0` runs on `M₁` at `0`, is carried during `[1, 3)` and runs on `M₂` at `3`; job `1` runs
on `M₁` at `1`, waits for the robot, is carried during `[3, 5)` and runs on `M₂` at `5`. -/
private theorem two_feasible : RobotFlowShopUnitWeightedLateJobsFeasible ([(2, 4, 1), (2, 6, 1)],
    0) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- The two jobs with that schedule are accepted. -/
example : robotFlowShopUnitWeightedLateJobsDec
    (bitEncode (([(2, 4, 1), (2, 6, 1)], 0) : RobotFlowShopUnitWeightedTardinessInstance)) = true :=
    by
  simp [robotFlowShopUnitWeightedLateJobsDec, bitDecode_bitEncode, two_feasible, WellFormed]

/-- Both transports start at `1` or later and the robot carries one job at a time, so one job
reaches `M₂` at `5` or later and completes after its due date: rejected. -/
example : robotFlowShopUnitWeightedLateJobsDec
    (bitEncode (([(2, 4, 1), (2, 5, 1)], 0) : RobotFlowShopUnitWeightedTardinessInstance)) =
    false := by
  have hf : ¬ RobotFlowShopUnitWeightedLateJobsFeasible ([(2, 4, 1), (2, 5, 1)], 0) := by
    rintro ⟨σ, ρ, ⟨-, hr, hd⟩, hc⟩
    have r0 := hr ⟨0, by decide⟩
    have r1 := hr ⟨1, by decide⟩
    have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    simp [transportTime] at r0 r1 d
    have late : ∀ j, dueDate ([(2, 4, 1), (2, 5, 1)], 0) j < σ 1 j + 1 → False := fun j h => by
      have := (Finset.single_le_sum (fun j _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)).trans hc
      fin_cases j <;> simp [weight] at this
    have l0 := late ⟨0, by decide⟩
    have l1 := late ⟨1, by decide⟩
    simp [dueDate] at l0 l1
    omega
  simp [robotFlowShopUnitWeightedLateJobsDec, bitDecode_bitEncode, hf]

/-- A late job of weight `0` costs nothing: with weight `0` on job `1` the schedule above meets
`K = 0`. -/
example : RobotFlowShopUnitWeightedLateJobsFeasible ([(2, 4, 1), (2, 5, 0)], 0) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- Lateness counts jobs, not time: one job one unit late with weight `1` meets `K = 1`. -/
example : RobotFlowShopUnitWeightedLateJobsFeasible ([(2, 4, 1), (2, 5, 1)], 1) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopUnitWeightedLateJobsDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) [true] = none := rfl
  simp [robotFlowShopUnitWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs
