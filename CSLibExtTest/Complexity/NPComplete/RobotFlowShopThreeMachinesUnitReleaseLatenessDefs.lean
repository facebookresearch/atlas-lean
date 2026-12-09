/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness

open RobotFlowShopThreeMachinesWeightedTardiness (IsRobotSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) :
    robotFlowShopThreeMachinesUnitReleaseLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible i := by
  simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, bitDecode_bitEncode]

/-- One job with unit transports, release date `0` and due date `d`, with bound `y⁺ - y⁻`. -/
private abbrev oneJob (d yp ym : ℕ) : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance :=
  ([(1, 1, 0, d)], (yp, ym))

/-- The job completes at `5`, its due date: lateness `0`. -/
private theorem oneJob_five_feasible :
    RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible (oneJob 5 0 0) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold IsRobotSchedule; decide, by decide, by decide⟩

/-- Every schedule completes the job at `5` or later, so a due date `4` gives lateness at
least `1`. -/
private theorem oneJob_four_infeasible :
    ¬ RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible (oneJob 4 0 0) := by
  rintro ⟨a, b, c, e, f, ⟨h, -⟩, -, hl⟩
  have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
  have h1 : f 0 + 1 + 0 ≤ 4 + 0 := hl 0
  omega

/-- The decision problem accepts the encoding of `oneJob 5 0 0`. -/
example :
    robotFlowShopThreeMachinesUnitReleaseLatenessDec (bitEncode (oneJob 5 0 0)) = true := by
  have hw : WellFormed (oneJob 5 0 0) := by unfold WellFormed; decide
  simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, bitDecode_bitEncode, hw,
    oneJob_five_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 4 0 0`. -/
example : WellFormed (oneJob 4 0 0) ∧
    robotFlowShopThreeMachinesUnitReleaseLatenessDec (bitEncode (oneJob 4 0 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, bitDecode_bitEncode,
    oneJob_four_infeasible]

/-- A negative bound `0 - 1`: completing at `5` with due date `6` is one unit early. -/
example : RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible (oneJob 6 0 1) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold IsRobotSchedule; decide, by decide, by decide⟩

/-- Malformed: no jobs. The feasibility predicate holds vacuously, the decision problem
rejects it. -/
example : RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible ([], (0, 0)) ∧
    ¬ WellFormed (([], (0, 0)) : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) ∧
    robotFlowShopThreeMachinesUnitReleaseLatenessDec
      (bitEncode (([], (0, 0)) : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance)) =
      false := by
  have hw :
      ¬ WellFormed (([], (0, 0)) : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    by unfold IsRobotSchedule; decide, by decide, by decide⟩, hw, ?_⟩
  simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopThreeMachinesUnitReleaseLatenessDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesUnitReleaseLatenessInstance) [true] = none :=
    rfl
  simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness
