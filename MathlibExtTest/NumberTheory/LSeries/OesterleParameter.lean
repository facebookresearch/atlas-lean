/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleParameter

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleParameter`. -/

namespace OesterleParameterTest

open MetaMathlibExt.OesterleFundamentalIdentity

#check @oesterleM_spec

example : oesterleM 4 = 3 / 2 := by simp [oesterleM]

example (d : ℕ) : oesterleU d 4 = (√d / 2) ^ (1 / (3 / 2 : ℝ)) := by simp [oesterleU, oesterleM]

end OesterleParameterTest
