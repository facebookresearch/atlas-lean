/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.AdaptiveSquareRootSum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for the adaptive square-root telescoping bound -/

open scoped BigOperators

-- An empty horizon gives equality even with a nonzero offset.
example (a : ℕ → ℝ) :
    (∑ t ∈ Finset.range 0, a t / Real.sqrt (4 + ∑ s ∈ Finset.range (t + 1), a s)) =
      2 * (Real.sqrt (4 + ∑ t ∈ Finset.range 0, a t) - Real.sqrt 4) := by
  simp

-- An all-zero prefix at offset zero contributes two terms of the form `0 / 0`.
example :
    let a : ℕ → ℝ := fun _ ↦ 0
    (∑ t ∈ Finset.range 2, a t / Real.sqrt (0 + ∑ s ∈ Finset.range (t + 1), a s)) = 0 ∧
      2 * (Real.sqrt (0 + ∑ t ∈ Finset.range 2, a t) - Real.sqrt 0) = 0 := by
  simp

-- At offset zero, increments 0, 4, 5 give roots 0, 2, 3 and sum 0 + 4/2 + 5/3.
example :
    let a : ℕ → ℝ := fun t ↦ if t = 1 then 4 else if t = 2 then 5 else 0
    (∑ t ∈ Finset.range 3, a t / Real.sqrt (0 + ∑ s ∈ Finset.range (t + 1), a s)) = 11 / 3 ∧
      2 * (Real.sqrt (0 + ∑ t ∈ Finset.range 3, a t) - Real.sqrt 0) = 6 ∧ (11 / 3 : ℝ) < 6 := by
  norm_num [Finset.sum_range_succ]

-- With offset 1 and increments 3, 5, the roots are 2, 3. The bound subtracts the initial root 1.
example :
    let a : ℕ → ℝ := fun t ↦ if t = 0 then 3 else 5
    (∑ t ∈ Finset.range 2, a t / Real.sqrt (1 + ∑ s ∈ Finset.range (t + 1), a s)) = 19 / 6 ∧
      2 * (Real.sqrt (1 + ∑ t ∈ Finset.range 2, a t) - Real.sqrt 1) = 4 ∧ (19 / 6 : ℝ) < 4 := by
  norm_num [Finset.sum_range_succ]

-- A downstream client bounds a single coordinate's squared gradients without an offset.
example (g : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, g t ^ 2 / Real.sqrt (∑ s ∈ Finset.range (t + 1), g s ^ 2)) ≤
      2 * Real.sqrt (∑ t ∈ Finset.range T, g t ^ 2) := by
  simpa only [zero_add, Real.sqrt_zero, sub_zero] using
    Real.sum_div_sqrt_prefix_le (fun t ↦ g t ^ 2) (fun t ↦ sq_nonneg (g t)) (ε := 0) le_rfl T
