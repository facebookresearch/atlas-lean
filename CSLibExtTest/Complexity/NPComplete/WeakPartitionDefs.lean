/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeakPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartition

open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionInstance) :
    weakPartitionDec (bitEncode i) = true ↔ WellFormed i ∧ WeakPartitionFeasible i := by
  simp [weakPartitionDec, bitDecode_bitEncode]

/-- `{1, 2}` and `{3}` are disjoint, nonempty and both sum to `3`: accepted. -/
example : weakPartitionDec (bitEncode ([1, 2, 3] : PartitionInstance)) = true := by
  have hw : WellFormed ([1, 2, 3] : PartitionInstance) := by unfold WellFormed; decide
  have hf : WeakPartitionFeasible [1, 2, 3] := ⟨{0, 1}, {2}, by decide, by decide, by decide,
    by decide⟩
  simp [weakPartitionDec, bitDecode_bitEncode, hw, hf]

/-- The sums of nonempty subsets of `1, 2, 4` are all different. -/
private theorem powers_infeasible : ¬ WeakPartitionFeasible [1, 2, 4] := by
  unfold WeakPartitionFeasible; decide

/-- The decision problem rejects the well-formed instance `[1, 2, 4]`. -/
example : WellFormed ([1, 2, 4] : PartitionInstance) ∧
    weakPartitionDec (bitEncode ([1, 2, 4] : PartitionInstance)) = false :=
  ⟨by unfold WellFormed; decide, by simp [weakPartitionDec, bitDecode_bitEncode, powers_infeasible]⟩

/-- The sets need not cover all elements: `{0}` and `{1}` balance `[2, 2, 5]`. -/
example : WeakPartitionFeasible [2, 2, 5] :=
  ⟨{0}, {1}, by decide, by decide, by decide, by decide⟩

/-- Zero sizes are malformed, although two zeros balance. -/
example : WeakPartitionFeasible [0, 0] ∧ ¬ WellFormed ([0, 0] : PartitionInstance) :=
  ⟨⟨{0}, {1}, by decide, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : weakPartitionDec [true] = false := by
  have h : bitDecode (α := PartitionInstance) [true] = none := rfl
  simp [weakPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeakPartition
