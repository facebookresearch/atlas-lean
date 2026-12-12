/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two one-operation jobs of weight `1`, both on machine `1`, with bound `K`. -/
private abbrev twoJobs (K : ℕ) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance :=
  ([(1, 1, 1), (1, 1, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) :
    twoMachineUnitNoWaitJobShopWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible i := by
  simp [twoMachineUnitNoWaitJobShopWeightedCompletionDec, bitDecode_bitEncode]

/-- Odd positions run on the other machine: the second operation of a job starting on machine
`2` runs on machine `1`. -/
example : machine ([(2, 2, 1)], 0) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ = 1 := by decide

/-- Job `0` runs at time `0` and job `1` at time `1`: weighted completion `1 + 2 = 3`. -/
private theorem twoJobs_three_feasible :
    TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible (twoJobs 3) :=
  ⟨fun o => o.1.1, by decide, by decide, fun j => j.1 + 1, by decide, by decide⟩

/-- Both jobs need machine `1`, so one completes at time `2` or later: the total weighted
completion time is at least `3`. -/
private theorem twoJobs_two_infeasible :
    ¬ TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible (twoJobs 2) := by
  rintro ⟨σ, hdis, -, C, hC, hsum⟩
  have h := hdis ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    (by decide) (by decide)
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, ((twoJobs 2).1.get j).2.2 * C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * C 0 + 1 * C 1 ≤ 2 at hsum
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  omega

/-- The decision problem accepts the encoding of `twoJobs 3`. -/
example : twoMachineUnitNoWaitJobShopWeightedCompletionDec (bitEncode (twoJobs 3)) = true := by
  have hw : WellFormed (twoJobs 3) := by unfold WellFormed; decide
  simp [twoMachineUnitNoWaitJobShopWeightedCompletionDec, bitDecode_bitEncode, hw,
    twoJobs_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 2`. -/
example : WellFormed (twoJobs 2) ∧
    twoMachineUnitNoWaitJobShopWeightedCompletionDec (bitEncode (twoJobs 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineUnitNoWaitJobShopWeightedCompletionDec, bitDecode_bitEncode,
    twoJobs_two_infeasible]

/-- Malformed but feasible: a job on machine `3` still has a schedule with completion `1`, and
the decision problem rejects it only through `WellFormed`. -/
example : TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible ([(3, 1, 1)], 1) ∧
    ¬ WellFormed (([(3, 1, 1)], 1) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) ∧
    twoMachineUnitNoWaitJobShopWeightedCompletionDec (bitEncode
      (([(3, 1, 1)], 1) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance)) = false := by
  have hw : ¬ WellFormed
      (([(3, 1, 1)], 1) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, fun _ => 1, by decide, by decide⟩, hw, ?_⟩
  simp [twoMachineUnitNoWaitJobShopWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: a job with no operation, whose completion time is otherwise unconstrained. -/
example :
    ¬ WellFormed (([(1, 0, 5)], 0) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) ∧
    TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible ([(1, 0, 5)], 0) := by
  refine ⟨by unfold WellFormed; decide, fun _ => 0, by decide, by decide, fun _ => 0,
    by decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineUnitNoWaitJobShopWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) [true] =
    none := rfl
  simp [twoMachineUnitNoWaitJobShopWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion
