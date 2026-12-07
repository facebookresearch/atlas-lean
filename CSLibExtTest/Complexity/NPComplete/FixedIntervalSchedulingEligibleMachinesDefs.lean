/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachinesDefs

namespace MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One machine, a job `[0, 2)` and a job `[s, f)`, both of weight `1` and eligible for machine
`0`; weight bound `W`. -/
private abbrev twoJobs (s f W : ℕ) : FixedIntervalSchedulingEligibleMachinesInstance :=
  (1, [(0, 2, 1, [0]), (s, f, 1, [0])], W)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : FixedIntervalSchedulingEligibleMachinesInstance) :
    fixedIntervalSchedulingEligibleMachinesDec (bitEncode i) = true ↔
      WellFormed i ∧ FixedIntervalSchedulingEligibleMachinesFeasible i := by
  simp [fixedIntervalSchedulingEligibleMachinesDec, bitDecode_bitEncode]

/-- Intervals that only touch do not conflict; intervals that overlap do. -/
example : ¬ Conflict (0, 2, 1, [0]) (2, 3, 1, [0]) ∧ Conflict (0, 2, 1, [0]) (1, 3, 1, [0]) := by
  unfold Conflict; decide

/-- Both jobs fit on the one machine, one after the other: weight `2`. -/
private theorem touching_feasible :
    FixedIntervalSchedulingEligibleMachinesFeasible (twoJobs 2 3 2) :=
  ⟨fun _ => some 0, by decide, by unfold Conflict; decide, by decide⟩

/-- Overlapping jobs cannot share the one machine, so at most one is scheduled and the weight
`2` is out of reach. -/
private theorem overlapping_infeasible :
    ¬ FixedIntervalSchedulingEligibleMachinesFeasible (twoJobs 1 3 2) := by
  unfold FixedIntervalSchedulingEligibleMachinesFeasible Conflict; decide

/-- Rejecting a job is allowed: the overlapping jobs reach weight `1`. -/
example : FixedIntervalSchedulingEligibleMachinesFeasible (twoJobs 1 3 1) :=
  ⟨fun j => if j.1 = 0 then some 0 else none, by decide, by unfold Conflict; decide, by decide⟩

/-- A job goes only to an eligible machine: a job eligible only for machine `1` cannot run on
machine `0`. -/
example : ¬ ∀ j : Fin 1, ∀ k : Fin 2, (fun _ => some 0) j = some k →
    (k : ℕ) ∈ (([(0, 1, 1, [1])] : List Job).get j).2.2.2 := by
  decide

/-- The decision problem accepts the encoding of the touching jobs. -/
example : fixedIntervalSchedulingEligibleMachinesDec (bitEncode (twoJobs 2 3 2)) = true := by
  have hw : WellFormed (twoJobs 2 3 2) := by unfold WellFormed; decide
  simp [fixedIntervalSchedulingEligibleMachinesDec, bitDecode_bitEncode, hw, touching_feasible]

/-- It rejects the encoding of the well-formed instance with overlapping jobs. -/
example : WellFormed (twoJobs 1 3 2) ∧
    fixedIntervalSchedulingEligibleMachinesDec (bitEncode (twoJobs 1 3 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [fixedIntervalSchedulingEligibleMachinesDec, bitDecode_bitEncode, overlapping_infeasible]

/-- Malformed but feasible: an empty interval `[2, 2)` does not conflict with the other job in
this example and can be scheduled, and the decision problem rejects the instance only through
`WellFormed`. -/
example : FixedIntervalSchedulingEligibleMachinesFeasible (twoJobs 2 2 2) ∧
    fixedIntervalSchedulingEligibleMachinesDec (bitEncode (twoJobs 2 2 2)) = false := by
  have hw : ¬ WellFormed (twoJobs 2 2 2) := by unfold WellFormed; decide
  refine ⟨⟨fun _ => some 0, by decide, by unfold Conflict; decide, by decide⟩, ?_⟩
  simp [fixedIntervalSchedulingEligibleMachinesDec, bitDecode_bitEncode, hw]

/-- Malformed: an eligible machine index that is not a machine. -/
example :
    ¬ WellFormed ((1, [(0, 1, 1, [1])], 1) : FixedIntervalSchedulingEligibleMachinesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : fixedIntervalSchedulingEligibleMachinesDec [true] = false := by
  have h : bitDecode (α := FixedIntervalSchedulingEligibleMachinesInstance) [true] = none := rfl
  simp [fixedIntervalSchedulingEligibleMachinesDec, h]

end MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines
