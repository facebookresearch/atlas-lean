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

-- For `h = 5` the least `m ≥ 1` with `5 ≤ 2(m² + m)` is `2`.
example : oesterleMNat 5 = 2 := by
  refine (isLeast_oesterleMNat 5).unique ⟨⟨by norm_num, by norm_num⟩, fun m ⟨h1, h2⟩ ↦ ?_⟩
  by_contra hm
  obtain rfl : m = 1 := by omega
  norm_num at h2

-- The statement holds for `h = 0`, where item 4 is vacuous.
example : 1 ≤ oesterleM 0 := (oesterleM_spec 0).1

end OesterleParameterTest
