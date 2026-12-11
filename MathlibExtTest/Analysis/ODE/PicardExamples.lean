/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.PicardExamples

open Filter Topology

-- The iterate `f₁` at `x = 1`.
example : Real.picardIterate 1 1 = 3 := by
  rw [(Real.picardIterate_zero_to_four 1).2.1]; norm_num

-- The general closed form at `k = 5`, adding the term `x ^ 10 / 1920`.
example (x : ℝ) : Real.picardIterate 5 x =
    2 + x ^ 2 + x ^ 4 / 4 + x ^ 6 / 24 + x ^ 8 / 192 + x ^ 10 / 1920 := by
  rw [Real.picardIterate_eq]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

-- At `x = 0` every iterate equals `2`, and the limit is `2 * exp 0 = 2`.
example : Tendsto (fun k ↦ Real.picardIterate k 0) atTop (𝓝 2) := by
  simpa using Real.tendsto_picardIterate 0

-- The parabola `3 x ^ 2` solves `x y' = 2 y` at `x = 5`.
example : (5 : ℝ) * deriv (fun x : ℝ ↦ 3 * x ^ 2) 5 = 2 * (3 * 5 ^ 2) :=
  Real.mul_deriv_const_mul_sq 3 5

-- Picard's hypotheses hold around `(-1, 7)`.
example : ∃ α > 0, ∃ L : ℝ, ∀ x ∈ Set.Icc (-1 - α) (-1 + α), ∀ y ∈ Set.Icc (7 - α) (7 + α),
    ∀ z ∈ Set.Icc (7 - α) (7 + α), |2 * y / x - 2 * z / x| ≤ L * |y - z| := by
  obtain ⟨α, hα, -, L, hL⟩ := Real.picard_hypotheses_two_mul_div (x₀ := -1) (by norm_num) 7
  exact ⟨α, hα, L, hL⟩

-- No solution of `x y' = 2 y` on the interval `(-1, 1)` passes through `(0, 1)`.
example : ¬ ∃ y : ℝ → ℝ, DifferentiableOn ℝ y (Set.Ioo (-1) 1) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, x * derivWithin y (Set.Ioo (-1) 1) x = 2 * y x) ∧ y 0 = 1 :=
  fun ⟨y, hd, he, h0⟩ ↦ one_ne_zero ((Real.exists_solution_at_zero_iff 1).mp
    ⟨Set.Ioo (-1) 1, y, ⟨by norm_num, by norm_num⟩, hd, he, h0⟩)
