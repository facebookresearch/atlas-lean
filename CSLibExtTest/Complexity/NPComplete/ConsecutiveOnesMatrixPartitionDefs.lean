/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

open ConsecutiveOnesMatrixAugmentation (HasConsecutiveOnes)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveOnesMatrixPartitionInstance) :
    consecutiveOnesMatrixPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ ConsecutiveOnesMatrixPartitionFeasible i := by
  simp [consecutiveOnesMatrixPartitionDec, bitDecode_bitEncode]

/-- The rows `110, 011, 101`: every pair of three columns. -/
private abbrev tri : ConsecutiveOnesMatrixPartitionInstance :=
  (3, [[true, true, false], [false, true, true], [true, false, true]])

/-- The three rows together lack consecutive ones in every column order. -/
example : ¬ HasConsecutiveOnes (entry tri) := by
  unfold HasConsecutiveOnes
  decide

/-- Splitting off the row `101` leaves `110, 011` in order and `101` after a swap. -/
private theorem tri_feasible : ConsecutiveOnesMatrixPartitionFeasible tri :=
  ⟨fun r => (r : ℕ) < 2, ⟨Equiv.refl _, by decide⟩, ⟨Equiv.swap 1 2, by decide⟩⟩

/-- The decision problem accepts the pair matrix, split into two groups. -/
example : consecutiveOnesMatrixPartitionDec (bitEncode tri) = true := by
  have hw : WellFormed tri := by unfold WellFormed; decide
  simp [consecutiveOnesMatrixPartitionDec, bitDecode_bitEncode, hw, tri_feasible]

/-- A row longer than the column count reads its extra entries never, so the instance is
feasible, but malformed. -/
example : ConsecutiveOnesMatrixPartitionFeasible ((1, [[true, false, true]]) :
      ConsecutiveOnesMatrixPartitionInstance) ∧
    ¬ WellFormed ((1, [[true, false, true]]) : ConsecutiveOnesMatrixPartitionInstance) :=
  ⟨⟨fun _ => true, ⟨Equiv.refl _, by decide⟩, ⟨Equiv.refl _, by decide⟩⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : consecutiveOnesMatrixPartitionDec [true] = false := by
  have h : bitDecode (α := ConsecutiveOnesMatrixPartitionInstance) [true] = none := rfl
  simp [consecutiveOnesMatrixPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
