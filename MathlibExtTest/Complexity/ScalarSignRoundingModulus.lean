/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ScalarSignRoundingModulus
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

example (x a : ℝ) (ha : |a| = 1) (hx : 3 ≤ |x ^ 2 - 1|) : 1 ≤ |x - a| := by
  have m := (scalar_sign_rounding_modulus 3 (by norm_num)).2
    (show |x - a| ∈ {d : ℝ | ∃ y b : ℝ, |b| = 1 ∧ 3 ≤ |y^2 - 1| ∧ d = |y-b|} from
      ⟨x, a, ha, hx, rfl⟩)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 3)
  have sign := Real.sqrt_nonneg (1 + 3)
  rw [show Real.sqrt (1 + 3) = 2 by nlinarith only [sq,sign]] at m
  linarith

-- Attainment at threshold `3`: `x = 2`, `a = 1` has defect `3` and distance `1 = √4 - 1`.
example : (|(2 : ℝ) - 1|) ∈ {d : ℝ | ∃ x a : ℝ, |a| = 1 ∧ 3 ≤ |x ^ 2 - 1| ∧ d = |x - a|} ∧
    |(2 : ℝ) - 1| = Real.sqrt (1 + 3) - 1 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 3)
  have sign := Real.sqrt_nonneg (1 + 3)
  refine ⟨⟨2, 1, abs_one, by norm_num, rfl⟩, ?_⟩
  rw [show Real.sqrt (1 + 3) = 2 by nlinarith only [sq, sign]]
  norm_num

-- Zero threshold: the minimum is `0`, attained at `x = a`.
example : IsLeast {d : ℝ | ∃ x a : ℝ, |a| = 1 ∧ 0 ≤ |x ^ 2 - 1| ∧ d = |x - a|} 0 := by
  have h := scalar_sign_rounding_modulus 0 le_rfl
  rwa [add_zero, Real.sqrt_one, sub_self] at h

example : (0 : ℝ) ∈ {d : ℝ | ∃ x a : ℝ, |a| = 1 ∧ 0 ≤ |x ^ 2 - 1| ∧ d = |x - a|} :=
  ⟨1, 1, abs_one, abs_nonneg _, by norm_num⟩

-- A direct call to the exercise at `δ = 1/1600`, `x = 0`, `a = -1`.
example : 169 * (1 / 1600 : ℝ) ≤ |(-1 : ℝ) - 0| ^ 2 := by
  have hs : Real.sqrt (1 / 1600) = 1 / 40 := by
    rw [show (1 / 1600 : ℝ) = (1 / 40) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine scalar_sign_rounding_exercise (1 / 1600) 0 (-1) ⟨by norm_num, le_rfl⟩
    (by norm_num) ?_
  rw [hs]
  norm_num
