/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance) :
    robotFlowShopThreeMachinesEqualReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i := by
  simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, bitDecode_bitEncode]

/-- One job with unit transports and release date `0`, processing time `1`, with bound `K`. -/
private abbrev oneJob (K : ℕ) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance :=
  ([(1, 1, 0)], 1, K)

/-- Operations at `0`, `2`, `4` and transports at `1`, `3`: the job completes at `5`. -/
private theorem oneJob_five_feasible :
    RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible (oneJob 5) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold IsEqualRobotSchedule; decide, by decide, by decide⟩

/-- Every schedule completes the job at `5` or later. -/
private theorem oneJob_four_infeasible :
    ¬ RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible (oneJob 4) := by
  rintro ⟨a, b, c, e, f, ⟨h, -⟩, -, hf⟩
  have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
  have h1 : f 0 + 1 ≤ 4 := hf 0
  omega

/-- The decision problem accepts the encoding of `oneJob 5`. -/
example : robotFlowShopThreeMachinesEqualReleaseMakespanDec (bitEncode (oneJob 5)) = true := by
  have hw : WellFormed (oneJob 5) := by unfold WellFormed; decide
  simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, bitDecode_bitEncode, hw,
    oneJob_five_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 4`. -/
example : WellFormed (oneJob 4) ∧
    robotFlowShopThreeMachinesEqualReleaseMakespanDec (bitEncode (oneJob 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, bitDecode_bitEncode,
    oneJob_four_infeasible]

/-- Malformed: no jobs. The feasibility predicate holds vacuously, the decision problem
rejects it. -/
example : RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible ([], 1, 0) ∧
    ¬ WellFormed (([], 1, 0) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance) ∧
    robotFlowShopThreeMachinesEqualReleaseMakespanDec
      (bitEncode (([], 1, 0) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance)) =
      false := by
  have hw :
      ¬ WellFormed (([], 1, 0) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    by unfold IsEqualRobotSchedule; decide, by decide, by decide⟩, hw, ?_⟩
  simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: processing time `0`. -/
example : ¬ WellFormed
    (([(1, 1, 0)], 0, 5) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance) := by
  unfold WellFormed; decide

/-- Operations of length `2` and transports of length `0`: two jobs two units apart. -/
example : IsEqualRobotSchedule 2 ![0, 0] ![0, 0] ![0, 2] ![2, 4] ![2, 4] ![4, 6] ![4, 6] := by
  unfold IsEqualRobotSchedule; decide

/-- Operations of length `2` on `M_1` starting at `0` and `1` overlap. -/
example : ¬ IsEqualRobotSchedule 2 ![0, 0] ![0, 0] ![0, 1] ![2, 4] ![2, 4] ![4, 6] ![4, 6] := by
  unfold IsEqualRobotSchedule; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopThreeMachinesEqualReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesEqualReleaseMakespanInstance) [true] = none :=
    rfl
  simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
