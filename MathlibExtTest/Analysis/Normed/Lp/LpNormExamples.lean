/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Lp.LpNormExamples

open MeasureTheory
open scoped ENNReal ComplexOrder

-- With `p = 1 / 2` on `ℝ²` the power sum is not subadditive.
example : ¬ ∀ a b : Fin 2 → ℝ, (∑ i, ‖(a + b) i‖ ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) ≤
    (∑ i, ‖a i‖ ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) +
      (∑ i, ‖b i‖ ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) :=
  LpNormExamples.not_triangle_rpow_sum le_rfl (by norm_num) (by norm_num)

-- In `ℓ²` the nowhere-vanishing sequences do not form an open set.
example : ¬ IsOpen {a : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ k, a k ≠ 0} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact LpNormExamples.not_isOpen_setOf_forall_ne_zero

-- Functions of opposite sign everywhere: equality forces the product to be nonnegative a.e.,
-- so for `f = 1`, `g = -1` on a probability space the triangle inequality is strict.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫ x, |(fun _ : X ↦ (1 : ℝ)) x + (fun _ : X ↦ (-1 : ℝ)) x| ∂μ ≠
      ∫ x, |(fun _ : X ↦ (1 : ℝ)) x| ∂μ + ∫ x, |(fun _ : X ↦ (-1 : ℝ)) x| ∂μ := by
  intro h
  have := (LpNormExamples.integral_abs_add_eq_iff (integrable_const _)
    (integrable_const _)).mp h
  obtain ⟨x, hx⟩ := this.exists
  norm_num at hx

-- The complex counterexample on any probability space, recovered with its witnesses' norms.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ f g : X → ℂ, ∫ x, ‖f x + g x‖ ∂μ = ∫ x, ‖f x‖ ∂μ + ∫ x, ‖g x‖ ∂μ ∧
      ∀ x, ¬ (0 : ℂ) ≤ f x * g x := by
  obtain ⟨f, g, -, -, h, hfg⟩ := LpNormExamples.exists_integral_norm_add_eq_not_mul_nonneg (μ := μ)
  exact ⟨f, g, h, hfg⟩
