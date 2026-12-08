/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# A weighted parallelogram lower bound

For `a, b > 0` and vectors `z`, `w` in a real inner product space,
`a ‖z + w‖ ^ 2 + b ‖z‖ ^ 2 ≥ a b / (a + b) ‖w‖ ^ 2`, with equality attained at
`z = -a / (a + b) • w` (an equality example, not an equality classification).

## Main results

* `InnerProductSpace.mul_norm_add_sq_add_mul_norm_sq_ge`
-/

@[expose] public section

namespace InnerProductSpace

/-- For `0 < a` and `0 < b`,
`a * ‖z + w‖ ^ 2 + b * ‖z‖ ^ 2 ≥ a * b / (a + b) * ‖w‖ ^ 2`. -/
theorem mul_norm_add_sq_add_mul_norm_sq_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z w : V) :
    a * ‖z + w‖ ^ 2 + b * ‖z‖ ^ 2 ≥ a * b / (a + b) * ‖w‖ ^ 2 := by
  have hab : (0 : ℝ) < a + b := by linarith
  have hab' : (a + b : ℝ) ≠ 0 := ne_of_gt hab
  have hx0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hy0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hCS : -(‖z‖ * ‖w‖) ≤ @inner ℝ V _ z w := by
    have h1 := @abs_real_inner_le_norm V _ _ z w
    have h2 := neg_abs_le (@inner ℝ V _ z w)
    linarith
  have hexp : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * @inner ℝ V _ z w + ‖w‖ ^ 2 :=
    @norm_add_sq_real V _ _ z w
  have key : a * ‖z + w‖ ^ 2 + b * ‖z‖ ^ 2 - a * b / (a + b) * ‖w‖ ^ 2 ≥ 0 := by
    have h1 : a * ‖z + w‖ ^ 2 + b * ‖z‖ ^ 2 - a * b / (a + b) * ‖w‖ ^ 2 =
      ((a + b) ^ 2 * ‖z‖ ^ 2 + 2 * a * (a + b) * @inner ℝ V _ z w + a ^ 2 * ‖w‖ ^ 2) / (a + b) := by
      rw [hexp]; field_simp; ring
    rw [h1]
    apply div_nonneg _ hab.le
    have hprod : 0 ≤ 2 * a * (a + b) * (@inner ℝ V _ z w + ‖z‖ * ‖w‖) := by
      apply mul_nonneg
      · apply mul_nonneg
        · apply mul_nonneg
          · linarith
          · linarith
        · linarith
      · linarith [hCS]
    nlinarith [sq_nonneg ((a + b) * ‖z‖ - a * ‖w‖), hprod]
  linarith

end InnerProductSpace
