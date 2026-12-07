/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RobotFlowShopUnitReleaseLatenessInstance) :
    robotFlowShopUnitReleaseLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopUnitReleaseLatenessFeasible i := by
  simp [robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode]

/-- An instance from its jobs `(rⱼ, tⱼ, dⱼ)` and the bound `y = y⁺ - y⁻`. -/
private abbrev mk (jobs : List (ℕ × ℕ × ℕ)) (y : ℕ × ℕ) : RobotFlowShopUnitReleaseLatenessInstance
    :=
  (jobs, y)

/-- Job `0` runs on `M₁` at `0`, is carried during `[1, 3)` and runs on `M₂` at `3`; job `1` runs
on `M₁` at `1`, waits for the robot, is carried during `[3, 5)` and runs on `M₂` at `5`: both
meet their due dates `4` and `6`. -/
private theorem two_feasible : RobotFlowShopUnitReleaseLatenessFeasible (mk [(0, 2, 4), (0, 2,
    6)] (0, 0)) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- The two jobs with that schedule are accepted. -/
example : robotFlowShopUnitReleaseLatenessDec
    (bitEncode (mk [(0, 2, 4), (0, 2, 6)] (0, 0))) = true := by
  have hw : WellFormed (mk [(0, 2, 4), (0, 2, 6)] (0, 0)) := List.cons_ne_nil _ _
  simp [robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode, hw, two_feasible]

/-- Both transports start at `1` or later and the robot carries one job at a time, so one job
reaches `M₂` at `5` or later and is late for due dates `4` and `5`: the well-formed instance is
rejected. -/
example : WellFormed (mk [(0, 2, 4), (0, 2, 5)] (0, 0)) ∧
    robotFlowShopUnitReleaseLatenessDec (bitEncode (mk [(0, 2, 4), (0, 2, 5)] (0, 0))) = false := by
  have hf : ¬ RobotFlowShopUnitReleaseLatenessFeasible (mk [(0, 2, 4), (0, 2, 5)] (0, 0)) := by
    rintro ⟨σ, ρ, ⟨-, hr, hd⟩, -, hL⟩
    have r0 := hr ⟨0, by decide⟩
    have r1 := hr ⟨1, by decide⟩
    have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have l0 := hL ⟨0, by decide⟩
    have l1 := hL ⟨1, by decide⟩
    simp [transportTime, dueDate] at r0 r1 d l0 l1
    omega
  exact ⟨List.cons_ne_nil _ _, by simp [robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode,
      hf]⟩

/-- A job released at `5` completes at `7` at the earliest: due date `7` is met, due date `6`
is not. -/
example : RobotFlowShopUnitReleaseLatenessFeasible (mk [(5, 0, 7)] (0, 0)) ∧
    ¬ RobotFlowShopUnitReleaseLatenessFeasible (mk [(5, 0, 6)] (0, 0)) := by
  refine ⟨⟨![![5], ![6]], ![6], ?_, by decide, by decide⟩, ?_⟩
  · unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
        SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
    decide
  rintro ⟨σ, ρ, ⟨⟨-, ht⟩, -, -⟩, hrel, hL⟩
  have t := ht ⟨0, by decide⟩
  have r := hrel ⟨0, by decide⟩
  have l := hL ⟨0, by decide⟩
  simp [transportTime, releaseDate, dueDate] at t r l
  omega

/-- The bound `(y⁺, y⁻)` stands for `y⁺ - y⁻`, which may be negative: a job completing at `2`
with due date `3` has lateness `-1 ≤ 0 - 1`, but not `-1 ≤ 0 - 2`. -/
example : RobotFlowShopUnitReleaseLatenessFeasible (mk [(0, 0, 3)] (0, 1)) ∧
    ¬ RobotFlowShopUnitReleaseLatenessFeasible (mk [(0, 0, 3)] (0, 2)) := by
  refine ⟨⟨![![0], ![1]], ![1], ?_, by decide, by decide⟩, ?_⟩
  · unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
        SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
    decide
  rintro ⟨σ, ρ, ⟨⟨-, ht⟩, -, -⟩, -, hL⟩
  have t := ht ⟨0, by decide⟩
  have l := hL ⟨0, by decide⟩
  simp [transportTime, dueDate] at t l
  omega

/-- No jobs is malformed (`L_max` needs a job), although every condition holds vacuously. -/
example : RobotFlowShopUnitReleaseLatenessFeasible (mk [] (0, 0)) ∧
    ¬ WellFormed (mk [] (0, 0)) := by
  refine ⟨⟨fun _ => Fin.elim0, Fin.elim0, ?_, fun j => j.elim0, fun j => j.elim0⟩,
    fun h => h rfl⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  exact ⟨⟨fun _ => ⟨fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩,
    fun j => j.elim0, fun j => j.elim0⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopUnitReleaseLatenessDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopUnitReleaseLatenessInstance) [true] = none := rfl
  simp [robotFlowShopUnitReleaseLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
