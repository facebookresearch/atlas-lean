/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreePartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreePartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ThreePartitionInstance) :
    threePartitionDec (bitEncode i) = true ↔ WellFormed i ∧ ThreePartitionFeasible i := by
  simp [threePartitionDec, bitDecode_bitEncode]

/-- The triple `1, 2, 3` sums to `6`: accepted with one bin. -/
example : threePartitionDec (bitEncode (([1, 2, 3], 6) : ThreePartitionInstance)) = true := by
  have hw : WellFormed (([1, 2, 3], 6) : ThreePartitionInstance) := by unfold WellFormed; decide
  have hf : ThreePartitionFeasible ([1, 2, 3], 6) := ⟨[0, 0, 0], rfl, by decide, by decide⟩
  simp [threePartitionDec, bitDecode_bitEncode, hw, hf]

/-- Six numbers split into the triples `{1, 2, 3}` and `{0, 0, 6}`, both summing to `6`. -/
example : ThreePartitionFeasible ([1, 2, 0, 3, 0, 6], 6) :=
  ⟨[0, 0, 1, 0, 1, 1], rfl, by decide, by decide⟩

/-- With three numbers there is one bin, which holds all of them, and `1 + 2 + 3 ≠ 5`. -/
private theorem five_infeasible : ¬ ThreePartitionFeasible ([1, 2, 3], 5) := by
  rintro ⟨assign, -, hlt, h⟩
  have h0 := hlt 0 (by decide)
  have h1 := hlt 1 (by decide)
  have h2 := hlt 2 (by decide)
  have hs := (h 0 (by decide)).2
  simp at h0 h1 h2
  simp [Finset.sum_range_succ, h0, h1, h2] at hs

/-- The decision problem rejects the well-formed instance `([1, 2, 3], 5)`. -/
example : WellFormed (([1, 2, 3], 5) : ThreePartitionInstance) ∧
    threePartitionDec (bitEncode (([1, 2, 3], 5) : ThreePartitionInstance)) = false :=
  ⟨by unfold WellFormed; decide, by simp [threePartitionDec, bitDecode_bitEncode, five_infeasible]⟩

/-- The empty list has no bins to fill: accepted for any target. -/
example : threePartitionDec (bitEncode (([], 7) : ThreePartitionInstance)) = true := by
  have hw : WellFormed (([], 7) : ThreePartitionInstance) := by unfold WellFormed; decide
  have hf : ThreePartitionFeasible ([], 7) := ⟨[], rfl, by decide, by decide⟩
  simp [threePartitionDec, bitDecode_bitEncode, hw, hf]

/-- A length that is not a multiple of three is malformed. -/
example : ¬ WellFormed (([3, 3], 6) : ThreePartitionInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threePartitionDec [true] = false := by
  have h : bitDecode (α := ThreePartitionInstance) [true] = none := rfl
  simp [threePartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreePartition
