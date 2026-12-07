/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SubsetProductDefs

namespace MetaMathlibExt.Complexity.NPComplete.SubsetProduct

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SubsetProductInstance) :
    subsetProductDec (bitEncode i) = true ↔ WellFormed i ∧ SubsetProductFeasible i := by
  simp [subsetProductDec, bitDecode_bitEncode]

/-- Selecting `2` and `3`, while skipping `5`, reaches the target product `6`. -/
example : subsetProductDec (bitEncode (([2, 5, 3], 6) : SubsetProductInstance)) = true := by
  have hw : WellFormed (([2, 5, 3], 6) : SubsetProductInstance) := by unfold WellFormed; decide
  have hf : SubsetProductFeasible ([2, 5, 3], 6) := ⟨[2, 3], by decide, rfl⟩
  simp [subsetProductDec, bitDecode_bitEncode, hw, hf]

/-- No sublist of `[2, 3]` has product `5`: the products are `1`, `2`, `3` and `6`. -/
private theorem five_infeasible : ¬ SubsetProductFeasible ([2, 3], 5) := by
  rintro ⟨s, hs, hp⟩
  have key : ∀ t ∈ ([2, 3] : List ℕ).sublists, t.prod ≠ 5 := by decide
  exact key s (List.mem_sublists.2 hs) hp

/-- The decision problem rejects the well-formed instance `([2, 3], 5)`. -/
example : WellFormed (([2, 3], 5) : SubsetProductInstance) ∧
    subsetProductDec (bitEncode (([2, 3], 5) : SubsetProductInstance)) = false :=
  ⟨by unfold WellFormed; decide, by simp [subsetProductDec, bitDecode_bitEncode, five_infeasible]⟩

/-- The empty sublist has product `1`, so the target `1` is always reached. -/
example : subsetProductDec (bitEncode (([2, 3], 1) : SubsetProductInstance)) = true := by
  have hw : WellFormed (([2, 3], 1) : SubsetProductInstance) := by unfold WellFormed; decide
  have hf : SubsetProductFeasible ([2, 3], 1) := ⟨[], List.nil_sublist _, rfl⟩
  simp [subsetProductDec, bitDecode_bitEncode, hw, hf]

/-- The list may repeat entries: `[2, 2]` reaches `4` by taking both copies. -/
example : SubsetProductFeasible ([2, 2], 4) := ⟨[2, 2], List.Sublist.refl _, rfl⟩

/-- A zero entry is malformed, even when selecting it reaches the target `0`. -/
example : SubsetProductFeasible ([0, 2], 0) ∧
    subsetProductDec (bitEncode (([0, 2], 0) : SubsetProductInstance)) = false := by
  have h : ¬ WellFormed (([0, 2], 0) : SubsetProductInstance) := by unfold WellFormed; decide
  exact ⟨⟨[0], by decide, rfl⟩, by simp [subsetProductDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : subsetProductDec [true] = false := by
  have h : bitDecode (α := SubsetProductInstance) [true] = none := rfl
  simp [subsetProductDec, h]

end MetaMathlibExt.Complexity.NPComplete.SubsetProduct
