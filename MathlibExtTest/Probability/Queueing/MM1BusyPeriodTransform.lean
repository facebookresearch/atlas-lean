/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.MM1BusyPeriodTransform
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Tests for the M/M/1 busy-period transform
-/

open Real Set MeasureTheory ProbabilityTheory.MM1BusyPeriod

-- With `λ = 1`, `μ = 2`: at `s = 0` the discriminant is `(μ − λ)² = 1` and the transform is `1`.
example : root 1 2 0 = 1 := by
  unfold root
  have : √((0 + 1 + 2 : ℝ) ^ 2 - 4 * 1 * 2) = 1 := by norm_num
  rw [this]; norm_num

-- At `s = 1` the discriminant is `8`, so the transform is `2 − √2`, not the other root `2 + √2`.
example : root 1 2 1 = 2 - √2 := by
  unfold root
  have : √((1 + 1 + 2 : ℝ) ^ 2 - 4 * 1 * 2) = 2 * √2 := by
    rw [show ((1 + 1 + 2 : ℝ) ^ 2 - 4 * 1 * 2) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [this]; ring

-- The other root `2 + √2` also solves the quadratic but lies outside `[0, 1]`.
example : (1 : ℝ) * (2 + √2) ^ 2 - (1 + 1 + 2) * (2 + √2) + 2 = 0 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith
example : (2 + √2 : ℝ) ∉ Icc (0 : ℝ) 1 := fun h => by
  have := Real.sqrt_nonneg 2; linarith [h.2]

-- The transform at `s = 1` is in `[0, 1]` and solves the busy-period equation
-- `x = 2 / (2 + (1 + 1 − x))`.
example : root 1 2 1 ∈ Icc (0 : ℝ) 1 := root_mem_Icc one_pos (by norm_num) zero_le_one
example : root 1 2 1 = 2 / (2 + (1 + 1 - 1 * root 1 2 1)) :=
  (busy_equation_iff_quadratic one_pos two_pos zero_le_one
    (root_mem_Icc one_pos (by norm_num) zero_le_one)).mpr
    (root_quadratic one_pos zero_le_two zero_le_one)

-- The transform of a point mass at `3` is `e^{−3s} ∈ [0, 1]`.
example (s : ℝ) (hs : 0 ≤ s) : lst (Measure.dirac (3 : ℝ)) s ∈ Icc (0 : ℝ) 1 :=
  lst_mem_Icc ((ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr
    (by norm_num)) hs

-- Selection through the busy equation: with `λ = 1`, `μ = 2`, `s = 0`, any `x ∈ [0, 1]` with
-- `x = 2 / (2 + (0 + 1 − x))` is the transform root, which is `1`.
example {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (he : x = 2 / (2 + (0 + 1 - 1 * x))) : x = 1 := by
  have hq := (busy_equation_iff_quadratic one_pos two_pos le_rfl hx).mp he
  have hr := eq_root_of_quadratic one_pos (by norm_num) le_rfl hx hq
  have h0 : root 1 2 0 = 1 := by
    unfold root
    have : √((0 + 1 + 2 : ℝ) ^ 2 - 4 * 1 * 2) = 1 := by norm_num
    rw [this]; norm_num
  rw [hr, h0]

-- Without `λ < μ` boundedness does not select: with `λ = 2`, `μ = 1`, `s = 0`, both `1/2` and `1`
-- lie in `[0, 1]` and solve `x = 1 / (1 + (0 + 2 − 2x))`.
example : (1 / 2 : ℝ) = 1 / (1 + (0 + 2 - 2 * (1 / 2))) ∧ (1 : ℝ) = 1 / (1 + (0 + 2 - 2 * 1)) := by
  norm_num
