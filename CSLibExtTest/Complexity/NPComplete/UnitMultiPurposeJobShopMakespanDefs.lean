/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three machines and two one-operation jobs: job `0` may run on machine `1` or `2`, job `1`
only on machine `1`; makespan bound `1`. -/
private abbrev yes : UnitMultiPurposeJobShopInstance := (3, [[[1, 2]], [[1]]], 1)

/-- Both one-operation jobs need machine `1`; makespan bound `1`. -/
private abbrev no : UnitMultiPurposeJobShopInstance := (3, [[[1]], [[1]]], 1)

example (i : UnitMultiPurposeJobShopInstance) :
    unitMultiPurposeJobShopMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitMultiPurposeJobShopMakespanFeasible i := by
  simp [unitMultiPurposeJobShopMakespanDec, bitDecode_bitEncode]

/-- Job `0` runs on machine `2` and job `1` on machine `1`, both at time `0`. -/
private theorem yes_feasible : UnitMultiPurposeJobShopMakespanFeasible yes :=
  ⟨fun t => if (t.1 : ℕ) = 0 then 2 else 1, fun _ => 0,
    by unfold IsUnitMPMSchedule eligible; decide, by decide⟩

/-- Both operations run on machine `1`, so they start at different times and one completes at
time `2`. -/
private theorem no_infeasible : ¬ UnitMultiPurposeJobShopMakespanFeasible no := by
  rintro ⟨μ, σ, ⟨hel, hinj, -⟩, hK⟩
  have a := hK ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hK ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have ma := hel ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  have mb := hel ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  change μ _ ∈ [1] at ma
  change μ _ ∈ [1] at mb
  simp only [List.mem_singleton] at ma mb
  have := hinj _ _ (ma.trans mb.symm) (by change σ _ + 1 ≤ 1 at a b; omega)
  exact absurd this (by decide)

/-- The decision problem accepts the encoding of `yes`. -/
example : unitMultiPurposeJobShopMakespanDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed IsMPMInstance; decide
  simp [unitMultiPurposeJobShopMakespanDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the encoding of the well-formed instance `no`. -/
example : WellFormed no ∧ unitMultiPurposeJobShopMakespanDec (bitEncode no) = false := by
  refine ⟨by unfold WellFormed IsMPMInstance; decide, ?_⟩
  simp [unitMultiPurposeJobShopMakespanDec, bitDecode_bitEncode, no_infeasible]

/-- Malformed: two machines instead of three. -/
example : ¬ WellFormed ((2, [[[1]]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- Malformed: a job with no operation. -/
example : ¬ WellFormed ((3, [[]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- Malformed: an operation with no eligible machine. -/
example : ¬ WellFormed ((3, [[[]]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- Malformed: machine `0` is outside `{1, 2, 3}`, and so is machine `4`. -/
example : ¬ WellFormed ((3, [[[0]]], 1) : UnitMultiPurposeJobShopInstance) ∧
    ¬ WellFormed ((3, [[[4]]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- The decision problem rejects a malformed instance's encoding even when it is feasible. -/
example :
    unitMultiPurposeJobShopMakespanDec
      (bitEncode ((2, [[[1]]], 1) : UnitMultiPurposeJobShopInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[[1]]], 1) : UnitMultiPurposeJobShopInstance) := by
    unfold WellFormed IsMPMInstance; decide
  simp [unitMultiPurposeJobShopMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitMultiPurposeJobShopMakespanDec [true] = false := by
  have h : bitDecode (α := UnitMultiPurposeJobShopInstance) [true] = none := rfl
  simp [unitMultiPurposeJobShopMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan
