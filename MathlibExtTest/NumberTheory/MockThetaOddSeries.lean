/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaOddSeries
import Mathlib.Tactic.NormNum.IsSquare

/-! # The first correction from the numerator of the odd-part series

The term of degree four of the cubed Euler product changes the predicted coefficient of
$q^9$ from nine to six. The preceding odd coefficients only see its constant term.
-/

open PowerSeries

namespace MetaMathlibExt.MockThetaOddTest

private lemma pentagonal_four : coeff 4 (pentagonalSeries ℤ) = 0 := by
  apply coeff_pentagonalSeries_eq_zero
  rintro ⟨j, hj⟩
  have h := two_mul_natCast_pentagonal j
  rw [hj] at h
  norm_num at h
  exact (show ¬ IsSquare (97 : ℤ) by norm_num) ⟨6 * j - 1, by nlinarith only [h]⟩

private lemma convolution (F H : ℤ⟦X⟧) (n : ℕ) :
    coeff n (F * H) = ∑ j ∈ Finset.range (n + 1), coeff j F * coeff (n - j) H := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

example : coeff 5 mockThetaV = 3 ∧ coeff 7 mockThetaV = 4 ∧ coeff 9 mockThetaV = 6 := by
  have ec : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, constantCoeff_qEulerProduct (by decide : 1 ≤ 1)]
  have numerator := congrArg (fun F : ℤ⟦X⟧ ↦ F ^ 3) (qEulerProduct_eq_expand 4 (by decide))
  rw [← map_pow] at numerator
  have h := mockThetaV_odd_generatingFunction
  rw [mul_assoc, numerator, qEulerProduct_eq_expand 2 two_ne_zero, qEulerProduct_one] at h
  have c (n : ℕ) := congrArg (coeff n) h
  have c₁ := c 1; have c₂ := c 2; have c₃ := c 3; have c₄ := c 4
  have q₁ : coeff 1 (pentagonalSeries ℤ ^ 3) = -3 := by
    rw [coeff_one_pow, ec, coeff_pentagonalSeries_one]; decide
  norm_num [-map_pow, convolution, Finset.sum_range_succ, coeff_expand, coeff_mk, ec, q₁,
    coeff_pentagonalSeries_one, coeff_pentagonalSeries_two, coeff_pentagonalSeries_three,
    pentagonal_four, coeff_mockThetaV_zero_one.2] at c₁ c₂ c₃ c₄
  exact ⟨by linarith, by linarith, by linarith⟩

end MetaMathlibExt.MockThetaOddTest
