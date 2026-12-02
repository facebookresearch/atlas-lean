/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SPerfectZeroMulSucc

open MetaMathlibExt

private theorem isSPerfect_zero_two_twentyOne : IsSPerfect {0, 2} 21 := by
  refine ⟨by decide, fun _ => 2, fun _ _ => by simp, by decide⟩

-- The proper divisor 9 of 63 is new but receives weight zero.
example : IsSPerfect {0, 2} 63 := by
  refine ⟨by decide, fun d => if d = 9 then 0 else 2, ?_, by decide⟩
  intro d _
  by_cases h : d = 9 <;> simp [h]

example : IsSPerfect {0, 2} 63 :=
  isSPerfect_zero_mul_succ 2 (by decide) 21 isSPerfect_zero_two_twentyOne
