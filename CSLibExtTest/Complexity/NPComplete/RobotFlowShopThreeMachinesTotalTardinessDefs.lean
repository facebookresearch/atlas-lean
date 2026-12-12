/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

open RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance
    RobotFlowShopThreeMachinesWeightedTardinessFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : RobotFlowShopThreeMachinesWeightedTardinessInstance) :
    robotFlowShopThreeMachinesTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  simp [robotFlowShopThreeMachinesTotalTardinessDec, bitDecode_bitEncode]

/-- One job with unit transports, due date `d` and weight `w`, with bound `0`. -/
private abbrev oneJob (d w : ℕ) : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(1, 1, d, w)], 0)

/-- Operations at `0`, `2`, `4` and transports at `1`, `3`: the job completes at its due date
`5`. -/
private theorem oneJob_five_feasible :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible (oneJob 5 1) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold RobotFlowShopThreeMachinesWeightedTardiness.IsRobotSchedule; decide, by decide⟩

/-- Every schedule completes the job at `5` or later, so a due date `4` costs at least `1`. -/
private theorem oneJob_four_infeasible :
    ¬ RobotFlowShopThreeMachinesWeightedTardinessFeasible (oneJob 4 1) := by
  rintro ⟨a, b, c, e, f, ⟨h, -⟩, hs⟩
  have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
  have hj := (Finset.single_le_sum
    (f := fun j => ((oneJob 4 1).1.get j).2.2.2 * (f j + 1 - ((oneJob 4 1).1.get j).2.2.1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  change 1 * (f 0 + 1 - 4) ≤ 0 at hj
  omega

/-- The decision problem accepts the encoding of `oneJob 5 1`. -/
example : robotFlowShopThreeMachinesTotalTardinessDec (bitEncode (oneJob 5 1)) = true := by
  have hw : WellFormed (oneJob 5 1) := by unfold WellFormed; decide
  simp [robotFlowShopThreeMachinesTotalTardinessDec, bitDecode_bitEncode, hw,
    oneJob_five_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 4 1`. -/
example : WellFormed (oneJob 4 1) ∧
    robotFlowShopThreeMachinesTotalTardinessDec (bitEncode (oneJob 4 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [robotFlowShopThreeMachinesTotalTardinessDec, bitDecode_bitEncode,
    oneJob_four_infeasible]

/-- Malformed: weight `2`. The weighted feasibility predicate accepts the instance, the
unweighted decision problem rejects it. -/
example : RobotFlowShopThreeMachinesWeightedTardinessFeasible (oneJob 5 2) ∧
    ¬ WellFormed (oneJob 5 2) ∧
    robotFlowShopThreeMachinesTotalTardinessDec (bitEncode (oneJob 5 2)) = false := by
  have hw : ¬ WellFormed (oneJob 5 2) := by unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold RobotFlowShopThreeMachinesWeightedTardiness.IsRobotSchedule; decide, by decide⟩,
    hw, ?_⟩
  simp [robotFlowShopThreeMachinesTotalTardinessDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopThreeMachinesTotalTardinessDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesWeightedTardinessInstance) [true] = none := rfl
  simp [robotFlowShopThreeMachinesTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness
