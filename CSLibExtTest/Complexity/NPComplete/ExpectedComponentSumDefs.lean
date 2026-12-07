/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ExpectedComponentSumDefs

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSum

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ExpectedComponentSumInstance) :
    expectedComponentSumDec (bitEncode i) = true ↔
      WellFormed i ∧ ExpectedComponentSumFeasible i := by
  simp [expectedComponentSumDec, bitDecode_bitEncode]

/-- Two unit vectors in two groups score `1 + 1 = 2`. -/
private theorem split_feasible :
    ExpectedComponentSumFeasible ((1, [[1], [1]], 2, 2) : ExpectedComponentSumInstance) :=
  ⟨fun c => c, by decide, by decide⟩

/-- The decision problem accepts two unit vectors in two groups with target `2`. -/
example : expectedComponentSumDec
    (bitEncode ((1, [[1], [1]], 2, 2) : ExpectedComponentSumInstance)) = true := by
  have hw : WellFormed ((1, [[1], [1]], 2, 2) : ExpectedComponentSumInstance) := by
    unfold WellFormed; decide
  simp [expectedComponentSumDec, bitDecode_bitEncode, hw, split_feasible]

/-- One group scores the coordinate sum `2`, below the target `3`. -/
private theorem one_group_infeasible :
    ¬ ExpectedComponentSumFeasible ((1, [[1], [1]], 1, 3) : ExpectedComponentSumInstance) := by
  unfold ExpectedComponentSumFeasible componentSum
  decide

/-- The decision problem rejects the well-formed single group with target `3`. -/
example : WellFormed ((1, [[1], [1]], 1, 3) : ExpectedComponentSumInstance) ∧
    expectedComponentSumDec
      (bitEncode ((1, [[1], [1]], 1, 3) : ExpectedComponentSumInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [expectedComponentSumDec, bitDecode_bitEncode, one_group_infeasible]

/-- Coordinates past the dimension are ignored through `getD`, so the long vector scores `1`. -/
private theorem long_feasible :
    ExpectedComponentSumFeasible ((1, [[1, 5]], 1, 1) : ExpectedComponentSumInstance) :=
  ⟨fun c => c, by decide, by decide⟩

/-- Well-formedness requires vectors of the stated dimension, so the decision problem rejects
the long vector. -/
example : ¬ WellFormed ((1, [[1, 5]], 1, 1) : ExpectedComponentSumInstance) ∧
    expectedComponentSumDec
      (bitEncode ((1, [[1, 5]], 1, 1) : ExpectedComponentSumInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[1, 5]], 1, 1) : ExpectedComponentSumInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [expectedComponentSumDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: zero groups, and the target `0`. -/
example : ¬ WellFormed ((1, [], 0, 1) : ExpectedComponentSumInstance) ∧
    ¬ WellFormed ((1, [[1]], 1, 0) : ExpectedComponentSumInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : expectedComponentSumDec [true] = false := by
  have h : bitDecode (α := ExpectedComponentSumInstance) [true] = none := rfl
  simp [expectedComponentSumDec, h]

end MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSum
