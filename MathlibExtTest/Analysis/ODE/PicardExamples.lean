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
example : PicardExamples.picardIterate 1 1 = 3 := by
  rw [(PicardExamples.picardIterate_zero_to_four 1).2.1]; norm_num

-- The general closed form at `k = 5`, adding the term `x ^ 10 / 1920`.
example (x : ℝ) : PicardExamples.picardIterate 5 x =
    2 + x ^ 2 + x ^ 4 / 4 + x ^ 6 / 24 + x ^ 8 / 192 + x ^ 10 / 1920 := by
  rw [PicardExamples.picardIterate_eq]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

-- At `x = 0` every iterate equals `2`, and the limit is `2 * exp 0 = 2`.
example : Tendsto (fun k ↦ PicardExamples.picardIterate k 0) atTop (𝓝 2) := by
  simpa using PicardExamples.tendsto_picardIterate 0

-- The parabola `3 x ^ 2` solves `x y' = 2 y` at `x = 5`.
example : (5 : ℝ) * deriv (fun x : ℝ ↦ 3 * x ^ 2) 5 = 2 * (3 * 5 ^ 2) :=
  PicardExamples.mul_deriv_const_mul_sq 3 5

-- Picard's hypotheses hold around `(-1, 7)`.
example : ∃ α > 0, ∃ L : ℝ, ∀ x ∈ Set.Icc (-1 - α) (-1 + α), ∀ y ∈ Set.Icc (7 - α) (7 + α),
    ∀ z ∈ Set.Icc (7 - α) (7 + α), |2 * y / x - 2 * z / x| ≤ L * |y - z| := by
  obtain ⟨α, hα, -, L, hL⟩ :=
    PicardExamples.picard_hypotheses_two_mul_div (x₀ := -1) (by norm_num) 7
  exact ⟨α, hα, L, hL⟩

-- No solution of `x y' = 2 y` near `0` passes through `(0, 1)`.
example : ¬ ∃ (r : ℝ) (y : ℝ → ℝ), 0 < r ∧ y 0 = 1 ∧
    ∀ x ∈ Set.Ioo (-r) r, ∃ v : ℝ, HasDerivAt y v x ∧ x * v = 2 * y x :=
  fun h ↦ one_ne_zero ((PicardExamples.exists_solution_mul_deriv_eq_two_mul_at_zero_iff 1).mp h)

-- The initial value `0` is attained by a solution on an interval of positive radius.
example : ∃ (r : ℝ) (y : ℝ → ℝ), 0 < r ∧ y 0 = 0 ∧
    ∀ x ∈ Set.Ioo (-r) r, ∃ v : ℝ, HasDerivAt y v x ∧ x * v = 2 * y x :=
  (PicardExamples.exists_solution_mul_deriv_eq_two_mul_at_zero_iff 0).mpr rfl
