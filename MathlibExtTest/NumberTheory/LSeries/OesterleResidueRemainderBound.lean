/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueRemainderBound

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleResidueRemainderBound`. -/

namespace OesterleResidueRemainderBoundTest

open MetaMathlibExt.OesterleFundamentalIdentity

#check @norm_residueRemainder_le
#check @residueRemainder
#check @residueRemainderConst

/-- The point `1 + iη'` lies on the indented path. -/
example {η η' : ℝ} (h : 0 < η') : (1 : ℂ) + η' * Complex.I ∈ indentedPath η η' := by
  left; left
  refine ⟨by simp, by simp [abs_of_pos h]⟩

end OesterleResidueRemainderBoundTest
