/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs

open RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance IsRobotSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is feasible; every
decoded instance is well formed. -/
example (i : RobotFlowShopThreeMachinesWeightedTardinessInstance) :
    robotFlowShopThreeMachinesWeightedLateJobsDec (bitEncode i) = true ↔
      RobotFlowShopThreeMachinesWeightedLateJobsFeasible i := by
  simp [robotFlowShopThreeMachinesWeightedLateJobsDec, bitDecode_bitEncode]

/-- One job with unit transports, due date `d` and weight `3`, with bound `K`. -/
private abbrev oneJob (d K : ℕ) : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(1, 1, d, 3)], K)

/-- Completing at its due date `5`, the job is not late, so no weight counts. -/
private theorem oneJob_on_time_feasible :
    RobotFlowShopThreeMachinesWeightedLateJobsFeasible (oneJob 5 0) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold IsRobotSchedule; decide, by decide⟩

/-- Every schedule completes the job at `5` or later, after the due date `4`, so its weight `3`
exceeds the bound `2`. -/
private theorem oneJob_late_infeasible :
    ¬ RobotFlowShopThreeMachinesWeightedLateJobsFeasible (oneJob 4 2) := by
  rintro ⟨a, b, c, e, f, ⟨h, -⟩, hs⟩
  have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
  have hmem : 0 ∈ Finset.univ.filter (fun j => ((oneJob 4 2).1.get j).2.2.1 < f j + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 4 < f 0 + 1
    omega
  have hj := (Finset.single_le_sum (f := fun j => ((oneJob 4 2).1.get j).2.2.2)
    (fun _ _ => Nat.zero_le _) hmem).trans hs
  change 3 ≤ 2 at hj
  omega

/-- The decision problem accepts the encoding of `oneJob 5 0`. -/
example : robotFlowShopThreeMachinesWeightedLateJobsDec (bitEncode (oneJob 5 0)) = true := by
  simp [robotFlowShopThreeMachinesWeightedLateJobsDec, bitDecode_bitEncode,
    oneJob_on_time_feasible]

/-- It rejects the encoding of `oneJob 4 2`. -/
example : robotFlowShopThreeMachinesWeightedLateJobsDec (bitEncode (oneJob 4 2)) = false := by
  simp [robotFlowShopThreeMachinesWeightedLateJobsDec, bitDecode_bitEncode,
    oneJob_late_infeasible]

/-- With bound `3` the late job's weight fits. -/
example : RobotFlowShopThreeMachinesWeightedLateJobsFeasible (oneJob 4 3) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4,
    by unfold IsRobotSchedule; decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopThreeMachinesWeightedLateJobsDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesWeightedTardinessInstance) [true] = none := rfl
  simp [robotFlowShopThreeMachinesWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
