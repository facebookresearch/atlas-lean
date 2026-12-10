/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DynamicStorageAllocationDefs

namespace MetaMathlibExt.Complexity.NPComplete.DynamicStorageAllocation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two size-`1` items alive on `[0, 2)` and `[1, 3)`, storage size `D`. -/
private abbrev overlap (D : ℕ) : DynamicStorageAllocationInstance := ([(1, 0, 2), (1, 1, 3)], D)

example (i : DynamicStorageAllocationInstance) :
    dynamicStorageAllocationDec (bitEncode i) = true ↔
      WellFormed i ∧ DynamicStorageAllocationFeasible i := by
  simp [dynamicStorageAllocationDec, bitDecode_bitEncode]

/-- An item of size `2` placed at `2` occupies the cells `2` and `3`. -/
example : storageInterval (([(2, 0, 1)], 3) : DynamicStorageAllocationInstance) (fun _ => 2)
    ⟨0, by decide⟩ = Finset.Icc 2 3 := rfl

/-- The items overlap in time, so they take the two different cells of a storage of size `2`. -/
private theorem overlap_two_feasible : DynamicStorageAllocationFeasible (overlap 2) :=
  ⟨fun a => a.1 + 1, by decide, by unfold storageInterval; decide,
    by unfold storageInterval; decide⟩

/-- In a storage of size `1` both items sit in cell `1` while both are present. -/
private theorem overlap_one_infeasible : ¬ DynamicStorageAllocationFeasible (overlap 1) := by
  rintro ⟨σ, h1, -, h3⟩
  have a : σ ⟨0, by decide⟩ = 1 := by
    have := h1 ⟨0, by decide⟩; change σ _ ∈ Finset.Icc 1 1 at this; simp at this; exact this
  have b : σ ⟨1, by decide⟩ = 1 := by
    have := h1 ⟨1, by decide⟩; change σ _ ∈ Finset.Icc 1 1 at this; simp at this; exact this
  have := h3 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨1, by
    show 1 ∈ Finset.Icc (σ _) (σ _ + 1 - 1) ∩ Finset.Icc (σ _) (σ _ + 1 - 1)
    rw [a, b]; decide⟩
  revert this; decide

/-- Items that do not overlap in time may share cell `1`. -/
example : DynamicStorageAllocationFeasible (([(1, 0, 1), (1, 1, 2)], 1) :
    DynamicStorageAllocationInstance) :=
  ⟨fun _ => 1, by decide, by unfold storageInterval; decide, by unfold storageInterval; decide⟩

/-- The decision problem accepts the encoding of `overlap 2`. -/
example : dynamicStorageAllocationDec (bitEncode (overlap 2)) = true := by
  have hw : WellFormed (overlap 2) := by unfold WellFormed; decide
  simp [dynamicStorageAllocationDec, bitDecode_bitEncode, hw, overlap_two_feasible]

/-- It rejects the encoding of the well-formed instance `overlap 1`. -/
example : WellFormed (overlap 1) ∧
    dynamicStorageAllocationDec (bitEncode (overlap 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [dynamicStorageAllocationDec, bitDecode_bitEncode, overlap_one_infeasible]

/-- Well-formedness does not ask an item to arrive before it departs. -/
example : WellFormed (([(1, 5, 2)], 1) : DynamicStorageAllocationInstance) := by
  unfold WellFormed; decide

private theorem rejects_malformed (i : DynamicStorageAllocationInstance)
    (h : ¬ WellFormed i) :
    dynamicStorageAllocationDec (bitEncode i) = false := by
  simp [dynamicStorageAllocationDec, bitDecode_bitEncode, h]

/-- An allocation of size zero is outside the instance domain. -/
example :
    dynamicStorageAllocationDec
      (bitEncode (([(0, 0, 1)], 1) : DynamicStorageAllocationInstance)) =
        false := by
  apply rejects_malformed _
  unfold WellFormed
  decide

/-- Malformed: departure time `0`, or storage size `0`. -/
example : ¬ WellFormed (([(1, 0, 0)], 1) : DynamicStorageAllocationInstance) ∧
    ¬ WellFormed (([], 0) : DynamicStorageAllocationInstance) := by
  unfold WellFormed; decide

private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := DynamicStorageAllocationInstance) bits = none) :
    dynamicStorageAllocationDec bits = false := by
  simp [dynamicStorageAllocationDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : dynamicStorageAllocationDec [true] = false :=
  rejects_undecodable [true] rfl

end MetaMathlibExt.Complexity.NPComplete.DynamicStorageAllocation
