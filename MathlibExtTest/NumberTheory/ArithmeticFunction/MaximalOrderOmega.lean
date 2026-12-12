/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MaximalOrderOmega

open ArithmeticFunction Filter Real

-- The alternative normalization uses a product in the numerator, including at a zero denominator.
example : limsup (fun n : ℕ ↦ (cardDistinctFactors n : ℝ) * Real.log (Real.log n) / Real.log n)
    atTop = 1 := by
  simpa only [div_div_eq_mul_div] using limsup_cardDistinctFactors_div_log_div_log_log
