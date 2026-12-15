/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Integrability of bounded nonnegative real functions on finite intervals -/

public section

open Set

namespace MeasureTheory

/-- A measurable real function bounded between zero and a constant is Lebesgue integrable
over every finite interval, in either orientation.

Source: derived here. -/
theorem intervalIntegrable_of_measurable_bounded_nonneg {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) (a b : ℝ) : IntervalIntegrable r volume a b := by
  have h (u v : ℝ) : IntegrableOn r (Ioc u v) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hr.aestronglyMeasurable C <|
      ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]; exact hC x
  exact ⟨h a b, h b a⟩

end MeasureTheory
