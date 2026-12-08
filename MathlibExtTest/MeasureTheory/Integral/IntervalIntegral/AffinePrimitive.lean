/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntervalIntegral.AffinePrimitive
import Mathlib.Tactic

/-! Tests for `MathlibExt.MeasureTheory.Integral.IntervalIntegral.AffinePrimitive`:

* **an interior point and an endpoint**: a continuous function whose primitive from `1` is
  `2 x - 2` on `[1, 3]` takes the value `2` at `2` and at `3`;
* **a constant**: the hypothesis holds for a constant function, whose primitive is affine. -/

namespace MathlibExtTest.MeasureTheory.AffinePrimitive

open MathlibExt

/-- A continuous function whose primitive from `1` is `-2 + 2 x` on `[1, 3]` is `2` at the interior
point `2` and at the endpoint `3`. -/
example (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc (1 : ℝ) 3, ∫ t in (1 : ℝ)..x, f t = -2 + 2 * x) : f 2 = 2 ∧ f 3 = 2 :=
  ⟨eqOn_Icc_of_integral_eq_affine hf (by norm_num) h 2 ⟨by norm_num, by norm_num⟩,
    eqOn_Icc_of_integral_eq_affine hf (by norm_num) h 3 ⟨by norm_num, le_rfl⟩⟩

/-- The constant `5` has the affine primitive `5 x` from `0`, and the theorem gives back `5`. -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, (fun _ : ℝ ↦ (5 : ℝ)) x = 5 :=
  eqOn_Icc_of_integral_eq_affine continuous_const zero_lt_one (c := 0)
    fun x _ ↦ by simp [mul_comm]

end MathlibExtTest.MeasureTheory.AffinePrimitive
