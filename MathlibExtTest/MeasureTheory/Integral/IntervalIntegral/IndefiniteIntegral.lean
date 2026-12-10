/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntervalIntegral.IndefiniteIntegral

/-! Tests: Fubini on the triangle for constant functions on `[0, 2]`, where both sides are
`∫₀² x dx = ∫₀² (2 - y) dy = 2`; and a function equal to `3` has the affine indefinite integral
`-3 + 3 x` on `[1, 2]`, so it is `3` almost everywhere there. -/

namespace MathlibExtTest.MeasureTheory.IndefiniteIntegral

open MathlibExt.MeasureTheory.IndefiniteIntegral _root_.MeasureTheory Set

example : ∫ x in (0 : ℝ)..2, (1 : ℝ) * ∫ _y in (0 : ℝ)..x, (1 : ℝ) =
    ∫ y in (0 : ℝ)..2, (1 : ℝ) * ∫ _x in y..2, (1 : ℝ) :=
  integral_mul_integral_swap (by norm_num) intervalIntegrable_const intervalIntegrable_const

example : ∀ᵐ x ∂(volume.restrict (Icc (1 : ℝ) 2)), (fun _ : ℝ => (3 : ℝ)) x = 3 :=
  ae_eq_of_integral_eq_affine (c := -3) (integrableOn_const (by simp) (by simp)) fun x _ => by
    simp; ring

end MathlibExtTest.MeasureTheory.IndefiniteIntegral
