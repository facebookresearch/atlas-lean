/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The Schur test for nonnegative integral kernels

If a nonnegative measurable kernel `K x y` has all row and column integrals at most `C`, then
the integral operator `f ↦ ∫ K x y * f x ∂μ` is bounded on `L²` with norm at most `C`:
`∫⁻ (∫⁻ K x y * f x ∂μ) ^ 2 ∂ν ≤ C ^ 2 * ∫⁻ f ^ 2 ∂μ` for nonnegative measurable `f`.

The proof applies the Cauchy–Schwarz inequality to `K = √K * √K` and Tonelli's theorem.

## Main results

* `MeasureTheory.lintegral_lintegral_mul_sq_le_of_kernel_bound`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-- **Schur test.** With `K` jointly measurable and `f` measurable, both taking nonnegative values, if `∫⁻ x, K x y ∂μ ≤ C` for all `y` and `∫⁻ y, K x y ∂ν ≤ C` for all `x`, then
`∫⁻ y, (∫⁻ x, K x y * f x ∂μ) ^ 2 ∂ν ≤ C ^ 2 * ∫⁻ x, f x ^ 2 ∂μ`. -/
theorem lintegral_lintegral_mul_sq_le_of_kernel_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (K : α → β → NNReal) (f : α → NNReal) (C : NNReal)
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f)
    (hrow : ∀ y, ∫⁻ x, (K x y : ENNReal) ∂μ ≤ C)
    (hcol : ∀ x, ∫⁻ y, (K x y : ENNReal) ∂ν ≤ C) :
    ∫⁻ y, (∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ∂μ) ^ (2 : ℝ) ∂ν ≤
      (C : ENNReal) ^ (2 : ℝ) * ∫⁻ x, (f x : ENNReal) ^ (2 : ℝ) ∂μ := by
  have hpoint : ∀ y,
      (∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ∂μ) ^ (2 : ℝ) ≤
        (C : ENNReal) * ∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ^ (2 : ℝ) ∂μ := by
    intro y
    have hholder := ENNReal.lintegral_mul_norm_pow_le
      (μ := μ)
      (f := fun x => (K x y : ENNReal))
      (g := fun x => (K x y : ENNReal) * (f x : ENNReal) ^ (2 : ℝ))
      (by fun_prop) (by fun_prop)
      (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hid : (∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ∂μ) =
        ∫⁻ x, (K x y : ENNReal) ^ (1 / 2 : ℝ) *
          ((K x y : ENNReal) * (f x : ENNReal) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ∂μ := by
      apply lintegral_congr
      intro x
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [← mul_assoc]
      rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ)
        (by norm_num) (by norm_num)]
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      rw [← ENNReal.rpow_mul]
      norm_num
    rw [hid]
    have hsquare := ENNReal.rpow_le_rpow hholder (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hsquare
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsquare
    norm_num at hsquare
    convert hsquare.trans (mul_le_mul (hrow y) le_rfl bot_le bot_le) using 1
    all_goals simp only [ENNReal.rpow_two]
  calc
    ∫⁻ y, (∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ∂μ) ^ (2 : ℝ) ∂ν
        ≤ ∫⁻ y, (C : ENNReal) *
            (∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ^ (2 : ℝ) ∂μ) ∂ν :=
      lintegral_mono hpoint
    _ = (C : ENNReal) * ∫⁻ y,
            (∫⁻ x, (K x y : ENNReal) * (f x : ENNReal) ^ (2 : ℝ) ∂μ) ∂ν := by
      rw [lintegral_const_mul]
      apply Measurable.lintegral_prod_left
      fun_prop
    _ = (C : ENNReal) * ∫⁻ x,
            (∫⁻ y, (K x y : ENNReal) * (f x : ENNReal) ^ (2 : ℝ) ∂ν) ∂μ := by
      rw [lintegral_lintegral_swap]
      fun_prop
    _ = (C : ENNReal) * ∫⁻ x,
            (f x : ENNReal) ^ (2 : ℝ) * (∫⁻ y, (K x y : ENNReal) ∂ν) ∂μ := by
      congr 1
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul]
      · apply lintegral_congr
        intro y
        ac_rfl
      · fun_prop
    _ ≤ (C : ENNReal) * ∫⁻ x,
            (f x : ENNReal) ^ (2 : ℝ) * (C : ENNReal) ∂μ := by
      gcongr with x
      exact hcol x
    _ = (C : ENNReal) ^ (2 : ℝ) * ∫⁻ x, (f x : ENNReal) ^ (2 : ℝ) ∂μ := by
      rw [lintegral_mul_const]
      · rw [ENNReal.rpow_two]
        simp only [pow_two]
        ac_rfl
      · fun_prop

end MeasureTheory
