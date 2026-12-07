/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Areas of planar sets from their vertical sections

Let `E ⊆ ℝ × ℝ` be measurable, let `f` and `g` be continuous real functions and let `a ≤ b`. If
`E` has no point over the outside of `[a, b]`, and over each `x ∈ (a, b)` its vertical section lies
between the open and the closed interval from `f x` to `g x`, then the area of `E` is
`∫ x in a..b, max (g x - f x) 0`. The sections over `a` and `b` may be anything, and each section
may hold any of its two endpoints: this covers sets bounded by graphs with any mix of strict and
weak inequalities, such as the intersection of a polygon with the region under a curve.

## Main results

* `MeasureTheory.volume_eq_ofReal_intervalIntegral_of_sections`.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **Area of a planar set from its vertical sections.** Let `E ⊆ ℝ × ℝ` be a measurable set,
`f` and `g` continuous real functions and `a ≤ b`. If `E` has no point `(x, y)` with `x ∉ [a, b]`,
and for every `x ∈ (a, b)` the vertical section `{y | (x, y) ∈ E}` contains the open interval
`(f x, g x)` and lies in the closed interval `[f x, g x]`, then the Lebesgue measure of `E` is
`∫ x in a..b, max (g x - f x) 0`.

Source: derived here from Tonelli's theorem (`Measure.prod_apply`): the section over each
`x ∈ (a, b)` has length `max (g x - f x) 0`, and the sections over `a` and `b` lie on two lines,
a null set. -/
theorem volume_eq_ofReal_intervalIntegral_of_sections {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h1 : ∀ x ∈ Ioo a b, Ioo (f x) (g x) ⊆ Prod.mk x ⁻¹' E)
    (h2 : ∀ x ∈ Ioo a b, Prod.mk x ⁻¹' E ⊆ Icc (f x) (g x))
    (h3 : ∀ x ∉ Icc a b, Prod.mk x ⁻¹' E = ∅) :
    volume E = ENNReal.ofReal (∫ x in a..b, max (g x - f x) 0) := by
  have hae : (fun x => volume (Prod.mk x ⁻¹' E)) =ᵐ[volume]
      (Ioo a b).indicator (fun x => ENNReal.ofReal (max (g x - f x) 0)) := by
    have hnull : volume ({a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    have hofr : ENNReal.ofReal (g x - f x) = ENNReal.ofReal (max (g x - f x) 0) := by
      rcases le_total (g x - f x) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    by_cases hx' : x ∈ Ioo a b
    · rw [indicator_of_mem hx']
      apply le_antisymm
      · calc volume (Prod.mk x ⁻¹' E) ≤ volume (Icc (f x) (g x)) := measure_mono (h2 x hx')
          _ = _ := by rw [Real.volume_Icc, hofr]
      · calc ENNReal.ofReal (max (g x - f x) 0) = volume (Ioo (f x) (g x)) := by
              rw [Real.volume_Ioo, hofr]
          _ ≤ _ := measure_mono (h1 x hx')
    · rw [indicator_of_notMem hx']
      have : x ∉ Icc a b := fun hc =>
        hx' ⟨lt_of_le_of_ne hc.1 (Ne.symm hx.1), lt_of_le_of_ne hc.2 hx.2⟩
      rw [h3 x this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hE, lintegral_congr_ae hae,
    lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  · exact ((hg.sub hf).max continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun x => le_max_right _ _)

end MeasureTheory
