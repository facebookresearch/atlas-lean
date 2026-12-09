/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardinessDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two one-operation jobs on machine `1`, each with due date `1` and weight `1`; bound `K`. -/
private abbrev twoJobs (K : ℕ) : TwoMachineUnitNoWaitJobShopWeightedTardinessInstance :=
  ([(1, 1, 1, 1), (1, 1, 1, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoMachineUnitNoWaitJobShopWeightedTardinessInstance) :
    twoMachineUnitNoWaitJobShopWeightedTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i := by
  simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, bitDecode_bitEncode]

/-- Odd positions run on the other machine: the second operation of a job starting on machine
`1` runs on machine `2`. -/
example : machine ([(1, 2, 0, 1)], 0) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ = 2 := by decide

/-- Job `0` runs at time `0` and job `1` at time `1`: only job `1` is late, by `1`. -/
private theorem twoJobs_one_feasible :
    TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible (twoJobs 1) :=
  ⟨fun o => o.1.1, by decide, by decide, fun j => j.1 + 1, by decide, by decide⟩

/-- Both jobs need machine `1` at time `0` to be on time, so one of them is late. -/
private theorem twoJobs_zero_infeasible :
    ¬ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible (twoJobs 0) := by
  rintro ⟨σ, hdis, -, C, hC, hsum⟩
  have h := hdis ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    (by decide) (by decide)
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, ((twoJobs 0).1.get j).2.2.2 * (C j - ((twoJobs 0).1.get j).2.2.1) ≤ 0
    at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * (C 0 - 1) + 1 * (C 1 - 1) ≤ 0 at hsum
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  omega

/-- Tardiness truncates at zero: a job finishing at time `1` with due date `5` costs nothing,
whatever its weight. -/
example : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible ([(2, 1, 5, 3)], 0) :=
  ⟨fun _ => 0, by decide, by decide, fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the encoding of `twoJobs 1`. -/
example : twoMachineUnitNoWaitJobShopWeightedTardinessDec (bitEncode (twoJobs 1)) = true := by
  have hw : WellFormed (twoJobs 1) := by unfold WellFormed; decide
  simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, bitDecode_bitEncode, hw,
    twoJobs_one_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 0`. -/
example : WellFormed (twoJobs 0) ∧
    twoMachineUnitNoWaitJobShopWeightedTardinessDec (bitEncode (twoJobs 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, bitDecode_bitEncode,
    twoJobs_zero_infeasible]

/-- Malformed but feasible: a job on machine `3` has an on-time schedule, and the decision
problem rejects it only through `WellFormed`. -/
example : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible ([(3, 1, 1, 1)], 0) ∧
    twoMachineUnitNoWaitJobShopWeightedTardinessDec (bitEncode
      (([(3, 1, 1, 1)], 0) : TwoMachineUnitNoWaitJobShopWeightedTardinessInstance)) = false := by
  have hw : ¬ WellFormed
      (([(3, 1, 1, 1)], 0) : TwoMachineUnitNoWaitJobShopWeightedTardinessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, fun _ => 1, by decide, by decide⟩, ?_⟩
  simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, bitDecode_bitEncode, hw]

/-- Malformed: a job with no operation. -/
example :
    ¬ WellFormed (([(1, 0, 0, 1)], 0) : TwoMachineUnitNoWaitJobShopWeightedTardinessInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineUnitNoWaitJobShopWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedTardinessInstance) [true] =
    none := rfl
  simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness
