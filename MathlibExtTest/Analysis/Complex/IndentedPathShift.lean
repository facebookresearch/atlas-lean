/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.IndentedPathShift

/-! Tests for `MathlibExt.Analysis.Complex.IndentedPathShift`. -/

namespace IndentedPathShiftTest

open Complex

/-- A value of `indentedPathIntegral`, computed from the definition: for `f(z) = Re z`, apex `0`
and `η = η' = 1`, the half-lines contribute `0` (`Re z = 0` on them), the two horizontal segments
cancel, and the upward segment on `Re z = -1` contributes `i ∫₋₁¹ (-1) dt = -2i`; reversing that
segment would give `2i`. -/
example : RectilinearRectangle.indentedPathIntegral (fun z => (z.re : ℂ)) 0 1 1 = -2 * I := by
  simp only [RectilinearRectangle.indentedPathIntegral, ofReal_zero, zero_add, mul_re, ofReal_re,
    I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, MeasureTheory.integral_zero, add_zero,
    ofReal_neg, ofReal_one, neg_mul, one_mul, add_re, neg_re, neg_zero, zero_sub, one_re,
    intervalIntegral.integral_neg, intervalIntegral.integral_const, sub_neg_eq_add, real_smul,
    ofReal_add, neg_add_rev, neg_add_cancel_comm]
  ring

end IndentedPathShiftTest
