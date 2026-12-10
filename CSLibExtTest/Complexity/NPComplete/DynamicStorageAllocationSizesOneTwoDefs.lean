/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DynamicStorageAllocationSizesOneTwoDefs

namespace MetaMathlibExt.Complexity.NPComplete.DynamicStorageAllocationSizesOneTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DynamicStorageAllocation (storageInterval)

/-- Two size-`1` items alive on `[0, 2)` and `[1, 3)`, storage size `D`. -/
private abbrev overlap (D : ℕ) : DynamicStorageAllocationSizesOneTwoInstance :=
  ([(1, 0, 2), (1, 1, 3)], D)

example (i : DynamicStorageAllocationSizesOneTwoInstance) :
    dynamicStorageAllocationSizesOneTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ DynamicStorageAllocationSizesOneTwoFeasible i := by
  simp [dynamicStorageAllocationSizesOneTwoDec, bitDecode_bitEncode]

/-- The overlapping items take the two cells of a storage of size `2`. -/
private theorem overlap_two_feasible : DynamicStorageAllocationSizesOneTwoFeasible (overlap 2) :=
  ⟨fun a => a.1 + 1, by decide, by unfold storageInterval; decide,
    by unfold storageInterval; decide⟩

/-- In a storage of size `1` both items sit in cell `1` while both are present. -/
private theorem overlap_one_infeasible :
    ¬ DynamicStorageAllocationSizesOneTwoFeasible (overlap 1) := by
  rintro ⟨σ, h1, -, h3⟩
  have a : σ ⟨0, by decide⟩ = 1 := by
    have := h1 ⟨0, by decide⟩; change σ _ ∈ Finset.Icc 1 1 at this; simp at this; exact this
  have b : σ ⟨1, by decide⟩ = 1 := by
    have := h1 ⟨1, by decide⟩; change σ _ ∈ Finset.Icc 1 1 at this; simp at this; exact this
  have := h3 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨1, by
    show 1 ∈ Finset.Icc (σ _) (σ _ + 1 - 1) ∩ Finset.Icc (σ _) (σ _ + 1 - 1)
    rw [a, b]; decide⟩
  revert this; decide

/-- The decision problem accepts the encoding of `overlap 2`. -/
example : dynamicStorageAllocationSizesOneTwoDec (bitEncode (overlap 2)) = true := by
  have hw : WellFormed (overlap 2) := by
    unfold WellFormed DynamicStorageAllocation.WellFormed; decide
  simp [dynamicStorageAllocationSizesOneTwoDec, bitDecode_bitEncode, hw, overlap_two_feasible]

/-- It rejects the encoding of the well-formed instance `overlap 1`. -/
example : WellFormed (overlap 1) ∧
    dynamicStorageAllocationSizesOneTwoDec (bitEncode (overlap 1)) = false := by
  refine ⟨by unfold WellFormed DynamicStorageAllocation.WellFormed; decide, ?_⟩
  simp [dynamicStorageAllocationSizesOneTwoDec, bitDecode_bitEncode, overlap_one_infeasible]

/-- An item of size `3` is well formed for the parent problem but not for this one, although
it fits in a storage of size `3`. -/
example : DynamicStorageAllocation.WellFormed (([(3, 0, 1)], 3) :
      DynamicStorageAllocationSizesOneTwoInstance) ∧
    DynamicStorageAllocationSizesOneTwoFeasible ([(3, 0, 1)], 3) ∧
    dynamicStorageAllocationSizesOneTwoDec (bitEncode (([(3, 0, 1)], 3) :
      DynamicStorageAllocationSizesOneTwoInstance)) = false := by
  have hw : ¬ WellFormed (([(3, 0, 1)], 3) : DynamicStorageAllocationSizesOneTwoInstance) := by
    unfold WellFormed DynamicStorageAllocation.WellFormed; decide
  refine ⟨by unfold DynamicStorageAllocation.WellFormed; decide,
    ⟨fun _ => 1, by decide, by unfold storageInterval; decide,
      by unfold storageInterval; decide⟩, ?_⟩
  simp [dynamicStorageAllocationSizesOneTwoDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : dynamicStorageAllocationSizesOneTwoDec [true] = false := by
  have h : bitDecode (α := DynamicStorageAllocationSizesOneTwoInstance) [true] = none := rfl
  simp [dynamicStorageAllocationSizesOneTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.DynamicStorageAllocationSizesOneTwo
