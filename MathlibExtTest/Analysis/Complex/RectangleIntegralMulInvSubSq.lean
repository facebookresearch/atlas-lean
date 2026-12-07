/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq

/-! Tests for `MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq`. -/

namespace RectangleIntegralMulInvSubSqTest

#check @RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq

/-- For `ψ(s) = s` the integral of `s / s²` around the unit square centred at `0` is `2πi`. -/
example : (RectilinearRectangle.ofBounds (-1) 1 (-1) 1).boundaryIntegral
    (fun s : ℂ => s * ((s - 0) ^ 2)⁻¹) = 2 * Real.pi * Complex.I * deriv (fun s : ℂ => s) 0 :=
  RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq (by simp) (by simp) (by simp)
    (by simp) isOpen_univ (Set.subset_univ _) differentiableOn_id

end RectangleIntegralMulInvSubSqTest
