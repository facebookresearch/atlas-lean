/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.WeightedMovingIntegral

/-! A constant kernel has zero Lipschitz cost, even when the two windows do not overlap. -/

open MeasureTheory

example {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (h : ∀ x, |f x| ≤ 1) :
    |(∫ x in (4 : ℝ)..5, f x) - ∫ x in (0 : ℝ)..1, f x| ≤ 8 := by
  have hbound := intervalIntegral.abs_sub_weighted_movingIntegral_le (a := 0) (b := 1)
    (by norm_num) hf h (w := fun _ => (1 : ℝ)) continuous_const (by simp)
    (D := 0) (by simp) 5 1
  norm_num at hbound
  exact hbound
