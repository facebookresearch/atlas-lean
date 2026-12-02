/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The double integral of `exp (-(c * |x - y|))` over a square

For a real `c ≠ 0` and `0 ≤ l`,

`∫_0^l ∫_0^l exp (-(c * |x - y|)) dy dx = 2 * l / c - 2 * (1 - exp (-(c * l))) / c ^ 2`.

The inner integral splits at `y = x`, where `|x - y|` changes sign. For `c > 0` the kernel
`exp (-(c * |x - y|))` is the correlation function of a stationary process with exponentially
decaying correlations, and the double integral divided by `l ^ 2` is the variance factor of its
average over `[0, l]`.

## Main results

* `integral_exp_neg_mul_abs_sub`: the inner integral,
  `∫_0^l exp (-(c * |x - y|)) dy = (1 - exp (-(c * x))) / c + (1 - exp (-(c * (l - x)))) / c`
  for `0 ≤ x ≤ l`.
* `integral_integral_exp_neg_mul_abs_sub`: the double integral.
-/

@[expose] public section

open Real Set

private lemma hasDerivAt_neg_mul_sub_left (c x y : ℝ) :
    HasDerivAt (fun y => -(c * (x - y))) c y := by
  have := (((hasDerivAt_id' y).const_sub x).const_mul c).fun_neg
  convert this using 1
  ring

private lemma hasDerivAt_neg_mul_sub_right (c x y : ℝ) :
    HasDerivAt (fun y => -(c * (y - x))) (-c) y := by
  have := (((hasDerivAt_id' y).sub_const x).const_mul c).fun_neg
  convert this using 1
  ring

private lemma hasDerivAt_neg_mul (c x : ℝ) : HasDerivAt (fun x => -(c * x)) (-c) x := by
  have := ((hasDerivAt_id' x).const_mul c).fun_neg
  convert this using 1
  ring

/-- **Inner integral of the exponential kernel**: for `c ≠ 0` and `0 ≤ x ≤ l`,
`∫_0^l exp (-(c * |x - y|)) dy = (1 - exp (-(c * x))) / c + (1 - exp (-(c * (l - x)))) / c`. -/
theorem integral_exp_neg_mul_abs_sub {c : ℝ} (hc : c ≠ 0) {l x : ℝ} (hx0 : 0 ≤ x)
    (hxl : x ≤ l) :
    ∫ y in (0 : ℝ)..l, exp (-(c * |x - y|)) =
      (1 - exp (-(c * x))) / c + (1 - exp (-(c * (l - x)))) / c := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun y => exp (-(c * |x - y|))) MeasureTheory.volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x l)]
  congr 1
  · have h1 : ∫ y in (0 : ℝ)..x, exp (-(c * |x - y|)) =
        ∫ y in (0 : ℝ)..x, exp (-(c * (x - y))) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx0] at hy
      simp only [abs_of_nonneg (sub_nonneg.2 hy.2)]
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => exp (-(c * (x - y))) / c)
      (fun y _ => by
        convert (hasDerivAt_neg_mul_sub_left c x y).exp.div_const c using 1
        field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, neg_zero, exp_zero, sub_zero]
    ring
  · have h1 : ∫ y in x..l, exp (-(c * |x - y|)) = ∫ y in x..l, exp (-(c * (y - x))) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hxl] at hy
      simp only [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hy.1)]
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -exp (-(c * (y - x))) / c)
      (fun y _ => by
        convert ((hasDerivAt_neg_mul_sub_right c x y).exp.fun_neg).div_const c using 1
        field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, neg_zero, exp_zero]
    ring

/-- **Double integral of the exponential kernel over a square**: for `c ≠ 0` and `0 ≤ l`,
`∫_0^l ∫_0^l exp (-(c * |x - y|)) dy dx = 2 * l / c - 2 * (1 - exp (-(c * l))) / c ^ 2`. -/
theorem integral_integral_exp_neg_mul_abs_sub {c : ℝ} (hc : c ≠ 0) {l : ℝ} (hl : 0 ≤ l) :
    ∫ x in (0 : ℝ)..l, ∫ y in (0 : ℝ)..l, exp (-(c * |x - y|)) =
      2 * l / c - 2 * (1 - exp (-(c * l))) / c ^ 2 := by
  have h1 : ∫ x in (0 : ℝ)..l, ∫ y in (0 : ℝ)..l, exp (-(c * |x - y|)) =
      ∫ x in (0 : ℝ)..l, ((1 - exp (-(c * x))) / c + (1 - exp (-(c * (l - x)))) / c) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hl] at hx
    exact integral_exp_neg_mul_abs_sub hc hx.1 hx.2
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (2 * x + exp (-(c * x)) / c - exp (-(c * (l - x))) / c) / c)
    (fun x _ => by
      convert ((((hasDerivAt_id' x).const_mul 2).add ((hasDerivAt_neg_mul c x).exp.div_const
        c)).sub ((hasDerivAt_neg_mul_sub_left c l x).exp.div_const c)).div_const c using 1
      field_simp
      ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, neg_zero, exp_zero, sub_self, sub_zero]
  field_simp
  ring
