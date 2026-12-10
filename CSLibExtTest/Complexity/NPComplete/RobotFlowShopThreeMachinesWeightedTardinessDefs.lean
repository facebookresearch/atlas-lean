/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is feasible; every
decoded instance is well formed. -/
example (i : RobotFlowShopThreeMachinesWeightedTardinessInstance) :
    robotFlowShopThreeMachinesWeightedTardinessDec (bitEncode i) = true ↔
      RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  simp [robotFlowShopThreeMachinesWeightedTardinessDec, bitDecode_bitEncode]

/-- One job with unit transports, due date `d` and weight `1`, with bound `0`. -/
private abbrev oneJob (d : ℕ) : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(1, 1, d, 1)], 0)

/-- Two jobs with unit transports, due date `9` and weight `1`, with bound `0`. -/
private abbrev twoJobs : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(1, 1, 9, 1), (1, 1, 9, 1)], 0)

/-- Operations at `0`, `2`, `4` and transports at `1`, `3`: the job completes at `5`, before its
due date `9`, and earliness costs nothing. -/
private theorem oneJob_nine_feasible :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible (oneJob 9) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold IsRobotSchedule; decide, by decide⟩

/-- Every schedule completes the job at `5` or later, so a due date `4` costs at least `1`. -/
private theorem oneJob_four_infeasible :
    ¬ RobotFlowShopThreeMachinesWeightedTardinessFeasible (oneJob 4) := by
  rintro ⟨a, b, c, e, f, ⟨h, -⟩, hs⟩
  have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
  have hj := (Finset.single_le_sum
    (f := fun j => ((oneJob 4).1.get j).2.2.2 * (f j + 1 - ((oneJob 4).1.get j).2.2.1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  change 1 * (f 0 + 1 - 4) ≤ 0 at hj
  omega

/-- The decision problem accepts the encoding of `oneJob 9`. -/
example : robotFlowShopThreeMachinesWeightedTardinessDec (bitEncode (oneJob 9)) = true := by
  simp [robotFlowShopThreeMachinesWeightedTardinessDec, bitDecode_bitEncode,
    oneJob_nine_feasible]

/-- It rejects the encoding of `oneJob 4`. -/
example : robotFlowShopThreeMachinesWeightedTardinessDec (bitEncode (oneJob 4)) = false := by
  simp [robotFlowShopThreeMachinesWeightedTardinessDec, bitDecode_bitEncode,
    oneJob_four_infeasible]

/-- Two jobs one step apart: the robot moves job `0` at `1` and `3` and job `1` at `2` and `4`. -/
example : IsRobotSchedule twoJobs ![0, 1] ![1, 2] ![2, 3] ![3, 4] ![4, 5] := by
  unfold IsRobotSchedule; decide

/-- The robot cannot carry both jobs from `M_1` to `M_2` in the same time unit. -/
example : ¬ IsRobotSchedule twoJobs ![0, 1] ![1, 1] ![2, 3] ![3, 4] ![4, 5] := by
  unfold IsRobotSchedule; decide

/-- Nor carry one job to `M_2` while carrying another to `M_3`. -/
example : ¬ IsRobotSchedule twoJobs ![0, 2] ![1, 3] ![2, 4] ![3, 5] ![4, 6] := by
  unfold IsRobotSchedule; decide

/-- Two jobs cannot start on `M_1` at the same time. -/
example : ¬ IsRobotSchedule twoJobs ![0, 0] ![1, 2] ![2, 3] ![3, 4] ![4, 5] := by
  unfold IsRobotSchedule; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopThreeMachinesWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesWeightedTardinessInstance) [true] = none := rfl
  simp [robotFlowShopThreeMachinesWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
