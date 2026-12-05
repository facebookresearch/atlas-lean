/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The dot product in the sup norm

For real vectors indexed by a finite type `ι`, with the sup norm of `ι → ℝ`, the dot product is
bounded by `|v ⬝ᵥ w| ≤ card ι * ‖v‖ * ‖w‖`. The bound is attained by the constant vectors `1`.

## Main results

* `Matrix.abs_dotProduct_le_card_mul_norm_mul_norm`: `|v ⬝ᵥ w| ≤ card ι * ‖v‖ * ‖w‖`.
-/

@[expose] public section

namespace Matrix

/-- **The dot product in the sup norm.** For real vectors `v, w : ι → ℝ` indexed by a finite type
`ι`, with the sup norm, `|v ⬝ᵥ w| ≤ card ι * ‖v‖ * ‖w‖`.

Source: derived here: each of the `card ι` terms `v i * w i` has absolute value at most
`‖v‖ * ‖w‖`. -/
theorem abs_dotProduct_le_card_mul_norm_mul_norm {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    |v ⬝ᵥ w| ≤ Fintype.card ι * ‖v‖ * ‖w‖ := by
  calc |v ⬝ᵥ w| = |∑ i, v i * w i| := rfl
    _ ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖v‖ * ‖w‖ := by
        gcongr with i
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (abs_nonneg _)
          (norm_nonneg _)
    _ = Fintype.card ι * ‖v‖ * ‖w‖ := by simp [mul_assoc]

end Matrix
