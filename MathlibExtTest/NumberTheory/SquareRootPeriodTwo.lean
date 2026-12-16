/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareRootPeriodTwo

-- √6 = [2; overline(2,4)] has period exactly two.
example : let f := fun x : ℝ ↦ (Int.fract x)⁻¹
    Function.minimalPeriod f (f (√6)) = 2 := by
  apply (GenContFract.sqrt_minimalPeriod_eq_two_iff (D := 6) (by decide) (by decide +kernel)).1.mpr
  have h : ⌊√(6 : ℝ)⌋ = 2 := Int.floor_eq_iff.mpr (by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    have := Real.sqrt_nonneg (6 : ℝ)
    constructor <;> norm_num <;> nlinarith)
  norm_num [h]

-- The remainder-one case must be excluded even though the divisibility condition holds.
example : let f := fun x : ℝ ↦ (Int.fract x)⁻¹
    Function.minimalPeriod f (f (√2)) ≠ 2 := by
  apply (GenContFract.sqrt_minimalPeriod_eq_two_iff (D := 2) (by decide) (by decide +kernel)).1.not.mpr
  have h : ⌊√(2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [h]
