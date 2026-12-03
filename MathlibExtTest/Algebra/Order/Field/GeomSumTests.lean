/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

open Finset MathlibExt

/-- For `x = 1/2` and `n = 2`, `1 + 2 + 4 = 7 ≤ 8 = ((1/2)^2 (1 - 1/2))⁻¹`. -/
example : ∑ i ∈ range (2 + 1), ((1 : ℝ) / 2)⁻¹ ^ i ≤ (((1 : ℝ) / 2) ^ 2 * (1 - 1 / 2))⁻¹ :=
  geom_sum_inv_le_of_lt_one (by norm_num) (by norm_num) 2

/-- The sum there is `7`, so the bound `8` is not attained. -/
example : ∑ i ∈ range (2 + 1), ((1 : ℝ) / 2)⁻¹ ^ i = 7 := by
  simp [sum_range_succ]
  norm_num

/-- For `n = 0` the bound reads `1 ≤ (1 - x)⁻¹`, here with `x = 1/3`. -/
example : ∑ i ∈ range (0 + 1), ((1 : ℚ) / 3)⁻¹ ^ i ≤ (((1 : ℚ) / 3) ^ 0 * (1 - 1 / 3))⁻¹ :=
  geom_sum_inv_le_of_lt_one (by norm_num) (by norm_num) 0
