/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.ArithmeticSamples

open Set Filter MeasureTheory
open scoped ENNReal Topology

-- The mass identity works on a cell not based at zero and for nonunit spacing.
example (f : ℝ → ℝ × ℝ) (hf : Integrable f) :
    (∫⁻ x in Ioc (-1 : ℝ) 1, ∑' k : ℤ, ‖f (x + k * 2)‖ₑ) = ∫⁻ x, ‖f x‖ₑ := by
  simpa only [show (-1 : ℝ) + 2 = 1 by norm_num] using
    (arithmetic_sample_mass_and_summability hf (-1) (show (0 : ℝ) < 2 by norm_num)).1

-- Almost every starting point also gives a summable negative-direction sequence.
example (f : ℝ → ℝ) (hf : Integrable f) : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
    Summable (fun n : ℕ ↦ ‖f (x - n)‖) := by
  have H := (arithmetic_sample_mass_and_summability hf 0 zero_lt_one).2
  simp only [zero_add, mul_one] at H
  filter_upwards [H] with x hx
  have hi : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) := neg_injective.comp Nat.cast_injective
  simpa only [Function.comp_def, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] using
    hx.comp_injective hi

-- The closed-interval result applies to |f| as an integrable representative too.
example (f : ℝ → ℝ) (hf : Integrable f) : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
    Tendsto (fun n : ℕ ↦ |f (x + n)|) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using ae_tendsto_unit_interval_nat_samples_zero hf.norm

-- A representative of zero can sample to one at the integers and zero at the half-integers.
example : ∃ f : ℝ → ℝ, Integrable f ∧ f =ᵐ[volume] 0 ∧
    (∀ n : ℕ, f n = 1) ∧ ∀ n : ℕ, f (1 / 2 + n) = 0 := by
  obtain ⟨f, _, hi, he, hs⟩ := exists_ae_zero_with_prescribed_arithmetic_samples
    (measurableSet_singleton (0 : ℝ)) (measure_singleton _)
  refine ⟨f, hi, he, fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa using hs 0 (by constructor <;> norm_num) n
  · simpa [Set.indicator_apply, show (1 / 2 : ℝ) ≠ 0 by norm_num] using
      hs (1 / 2) (by constructor <;> norm_num) n
