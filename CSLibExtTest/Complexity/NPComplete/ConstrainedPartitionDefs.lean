/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConstrainedPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ConstrainedPartitionInstance) :
    constrainedPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ ConstrainedPartitionFeasible i := by
  simp [constrainedPartitionDec, bitDecode_bitEncode]

/-- A witness can be checked by enumerating subsets of the finite set of positions. -/
private theorem feasible_finite (i : ConstrainedPartitionInstance) :
    ConstrainedPartitionFeasible i ↔
      ∃ A ∈ (Finset.range i.1.length).powerset,
        ∑ j ∈ A, i.1.getD j 0 = ∑ j ∈ Finset.range i.1.length \ A, i.1.getD j 0 ∧
          i.2.2.2 ≤ (i.2.2.1.toFinset.filter fun j => (j ∈ A ↔ i.2.1 ∈ A)).card := by
  simp only [ConstrainedPartitionFeasible, Finset.mem_powerset]

/-- The two weights split evenly; selecting position `0` puts one member of `S` on the side of
the distinguished position. -/
example : constrainedPartitionDec (bitEncode (([2, 2], 0, [0, 1], 1) :
    ConstrainedPartitionInstance)) = true := by
  have hw : WellFormed (([2, 2], 0, [0, 1], 1) : ConstrainedPartitionInstance) := by
    unfold WellFormed; decide
  have hf : ConstrainedPartitionFeasible (([2, 2], 0, [0, 1], 1) : ConstrainedPartitionInstance) :=
    ⟨{0}, by decide, by decide, by decide⟩
  simp [constrainedPartitionDec, bitDecode_bitEncode, hw, hf]

/-- Raising the required count to two rules out both balanced splits. -/
example : WellFormed (([2, 2], 0, [0, 1], 2) : ConstrainedPartitionInstance) ∧
    constrainedPartitionDec (bitEncode (([2, 2], 0, [0, 1], 2) :
      ConstrainedPartitionInstance)) = false := by
  have hf : ¬ ConstrainedPartitionFeasible (([2, 2], 0, [0, 1], 2) :
      ConstrainedPartitionInstance) := by
    rw [feasible_finite]
    decide
  exact ⟨by unfold WellFormed; decide,
    by simp [constrainedPartitionDec, bitDecode_bitEncode, hf]⟩

/-- A repeated position in `S` is counted once, not twice. -/
example : WellFormed (([2, 2], 0, [0, 0], 2) : ConstrainedPartitionInstance) ∧
    ¬ ConstrainedPartitionFeasible (([2, 2], 0, [0, 0], 2) : ConstrainedPartitionInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rw [feasible_finite]
  decide

/-- Missing weights read as `0` through `getD`, so weights of `0` balance with the empty side. -/
private theorem zeros_feasible :
    ConstrainedPartitionFeasible (([0, 0], 0, [0], 1) : ConstrainedPartitionInstance) :=
  ⟨∅, by decide, by decide, by decide⟩

/-- Well-formedness requires positive weights, so the decision problem rejects the zeros. -/
example : ¬ WellFormed (([0, 0], 0, [0], 1) : ConstrainedPartitionInstance) ∧
    constrainedPartitionDec (bitEncode (([0, 0], 0, [0], 1) :
      ConstrainedPartitionInstance)) = false := by
  have hw : ¬ WellFormed (([0, 0], 0, [0], 1) : ConstrainedPartitionInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [constrainedPartitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a distinguished index equal to the list length, a position of `S` out of range,
and the count `0`. -/
example : ¬ WellFormed (([2, 2], 2, [0], 1) : ConstrainedPartitionInstance) ∧
    ¬ WellFormed (([2, 2], 0, [2], 1) : ConstrainedPartitionInstance) ∧
    ¬ WellFormed (([2, 2], 0, [0], 0) : ConstrainedPartitionInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : constrainedPartitionDec [true] = false := by
  have h : bitDecode (α := ConstrainedPartitionInstance) [true] = none := rfl
  simp [constrainedPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition
