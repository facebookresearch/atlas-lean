/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.ConfluentHypergeometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for Kummer's confluent hypergeometric function

Closed forms that check the definition and the Euler integral independently:
`M(a, a, z) = e^z` for `a > 0` from the series, `M(1, 2, z) = (e^z - 1) / z` for `z ≠ 0` from the
integral `∫₀¹ e^{z x} dx`, and Kummer's transformation on that closed form.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.ConfluentHypergeometric

open MetaMathlibExt.GeneralizedHypergeometric Real
open scoped Nat

/-- `M(a, a, z) = e^z` for `a > 0`: every coefficient is `1 / n!`. -/
theorem confluentHypergeometric_self {a : ℝ} (ha : 0 < a) (z : ℝ) :
    confluentHypergeometric a a z = Real.exp z := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [← h.tsum_eq, confluentHypergeometric]
  congr 1
  funext n
  have hP := (ascPochhammer_pos n a ha).ne'
  simp only [generalizedHypergeometricCoefficient, Multiset.map_singleton,
    Multiset.prod_singleton]
  field_simp

/-- `M(1, 2, z) = (e^z - 1) / z` for `z ≠ 0`, from Euler's integral with `a = c = 1`. -/
theorem confluentHypergeometric_one_two {z : ℝ} (hz : z ≠ 0) :
    confluentHypergeometric 1 2 z = (Real.exp z - 1) / z := by
  have h := integral_exp_mul_rpow_mul_one_sub_rpow (a := 1) (c := 1) one_pos one_pos z
  have hint : ∫ x in (0 : ℝ)..1, Real.exp (z * x) * x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1) =
      (Real.exp z - 1) / z := by
    simp only [sub_self, Real.rpow_zero, mul_one]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hz, integral_exp]
    simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
    field_simp
  rw [hint, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one, Real.Gamma_two] at h
  rw [h]
  ring

/-- `M(1, 2, 0) = 1`. -/
example : confluentHypergeometric 1 2 0 = 1 := confluentHypergeometric_zero 1 2

/-- Kummer's transformation with `a = c = 1` agrees with the closed form `(e^z - 1) / z`, for
`z ≠ 0`. -/
example {z : ℝ} (hz : z ≠ 0) :
    Real.exp z * confluentHypergeometric 1 2 (-z) = (Real.exp z - 1) / z := by
  rw [confluentHypergeometric_one_two (neg_ne_zero.mpr hz), Real.exp_neg]
  have := (Real.exp_pos z).ne'
  field_simp
  ring

/-- Kummer's function is positive, here at a negative argument. -/
example : 0 < confluentHypergeometric (1 / 2) (1 / 2 + 3) (-10) :=
  confluentHypergeometric_pos (by norm_num) (by norm_num) (-10)

end MathlibExtTest.Analysis.SpecialFunctions.ConfluentHypergeometric
