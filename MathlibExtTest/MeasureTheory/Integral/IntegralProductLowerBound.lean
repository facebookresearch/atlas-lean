/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntegralProductLowerBound
import Mathlib.MeasureTheory.Measure.Count

open Set MeasureTheory Filter
open scoped NNReal ENNReal

-- On an infinite counting space, two finite integrals cannot satisfy the product hypothesis.
example (f g : ℕ → ℝ≥0∞) (h : ∀ n, 1 ≤ f n * g n) :
    (∫⁻ n, f n ∂Measure.count) = ∞ ∨ (∫⁻ n, g n ∂Measure.count) = ∞ := by
  have he := measure_univ_sq_le_mul_lintegral (μ := Measure.count) (f := f) (g := g)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable (Eventually.of_forall h)
  by_contra! hn
  apply ENNReal.mul_ne_top hn.1 hn.2
  apply top_unique
  simpa [Measure.count_univ] using he

-- A strictly positive reciprocal pair satisfies the probability inequality without an upper bound.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ≥0) (hf : Measurable f) (hpos : ∀ᵐ x ∂μ, f x ≠ 0) :
    1 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, ((f x)⁻¹ : ℝ≥0) ∂μ := by
  apply one_le_mul_lintegral_of_one_le_mul hf hf.inv
  exact hpos.mono fun x hx ↦ (mul_inv_cancel₀ hx).ge

-- If both atoms have positive mass, equality excludes two distinct values of the first factor.
example (μ : Measure Bool) [IsProbabilityMeasure μ] (ht : μ {true} ≠ 0) (hs : μ {false} ≠ 0)
    (f g : Bool → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hn : 0 ≤ᵐ[μ] f)
    (hfg : ∀ᵐ x ∂μ, 1 ≤ f x * g x) (hne : f true ≠ f false) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≠ 1 := by
  intro he
  obtain ⟨c, _, hc, _⟩ := (integral_mul_integral_eq_one_iff hf hg hn hfg).mp he
  exact hne ((ae_iff_of_countable.mp hc true ht).trans (ae_iff_of_countable.mp hc false hs).symm)

-- At a Dirac mass the two constants only have to be attained at the atom, not everywhere.
example (f g : Bool → ℝ) (hf : f true = 2) (hg : g true = 1 / 2) :
    (∫ x, f x ∂Measure.dirac true) * (∫ x, g x ∂Measure.dirac true) = 1 := by
  apply (integral_mul_integral_eq_one_iff (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (by change ∀ᵐ x ∂Measure.dirac true, (0 : ℝ) ≤ f x; simp [hf]) (by simp [hf, hg])).mpr
  refine ⟨2, by norm_num, ?_, ?_⟩ <;> simp [EventuallyEq, hf, hg]
