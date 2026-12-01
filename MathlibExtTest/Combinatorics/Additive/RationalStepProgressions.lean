/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RationalStepProgressions
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt
open scoped Pointwise

-- Clear denominators before evaluating either sum or difference set. These two examples
-- exercise, respectively, fewer than q steps and a positive index that is a multiple of q.
private def shortProgression : Finset ℤ := {0, 3, 6, 12, 13, 14}
private def largeStep : Finset ℤ := {0, 2, 4, 8, 11, 14}

example : (shortProgression + shortProgression).card = 18 ∧
    (shortProgression - shortProgression).card = 25 := by decide

example : (largeStep + largeStep).card = 17 ∧
    (largeStep - largeStep).card = 23 := by decide

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 2 (1 / 3)) := by
  apply not_isMSTDSet_intervalAP_rat_diff 3 2 4 (1 / 3) (by decide) 0 1 3
    (by decide) (by decide) (by decide) (by norm_num) (by decide)
  exact Or.inl (by decide)

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 2 (3 / 2)) := by
  apply not_isMSTDSet_intervalAP_rat_diff 3 2 4 (3 / 2) (by decide) 1 1 2
    (by decide) (by decide) (by decide) (by norm_num) (by decide)
  exact Or.inr ⟨by decide, by norm_num⟩
