/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.WeightedMeasureSupport

open MeasureTheory Set Filter
open scoped ENNReal NNReal

-- Absolute continuity cannot lose an atom of positive weight.
example (f g : Bool → ℝ≥0∞) (hf : f false ≠ 0)
    (hac : (Measure.dirac false).withDensity f ≪ (Measure.dirac false).withDensity g) :
    g false ≠ 0 := by
  have h := (withDensity_ac_iff_support_imp Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp hac
  simpa [hf] using h

-- Infinite weights are allowed in the support test.
example (μ : Measure Bool) : μ.withDensity (fun _ ↦ (∞ : ℝ≥0∞)) ≪
    μ.withDensity (fun _ ↦ (2 : ℝ≥0∞)) :=
  (withDensity_ac_iff_support_imp aemeasurable_const aemeasurable_const).mpr
    (ae_of_all _ fun _ _ ↦ by norm_num)

-- The quotient really reconstructs the first measure even where both weights vanish.
example (μ : Measure Bool) (f g : Bool → ℝ≥0∞) (hf : f false = 0) (hg : g false = 0)
    (hg' : g true = 2) :
    (μ.withDensity g).withDensity (fun x ↦ f x / g x) = μ.withDensity f := by
  apply (withDensity_div_eq_iff_ac Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable (ae_of_all _ fun b ↦ ?_)).mpr
  · apply (withDensity_ac_iff_support_imp Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr
    exact ae_of_all _ fun b ↦ by cases b <;> simp [*]
  · cases b <;> simp [*]

-- Conversely, reconstruction by a ratio cannot create mass at an atom of zero denominator.
example (f g : Bool → ℝ≥0∞) (hg : g true = 0)
    (he : ((Measure.dirac true).withDensity g).withDensity (fun x ↦ f x / g x) =
      (Measure.dirac true).withDensity f) : f true = 0 := by
  have h := (withDensity_div_eq_iff_ac Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable (by simp [hg])).mp he
  have hs := (withDensity_ac_iff_support_imp Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp h
  simpa [hg] using hs

-- For a finite point mass, the exercise forces positivity at its atom.
example (h : Bool → ℝ≥0) (hac : Measure.dirac true ≪
    (Measure.dirac true).withDensity (fun x ↦ (h x : ℝ≥0∞))) : 0 < h true := by
  let m : FiniteMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  have he := m.withDensity_reverse_ac_iff_positive (h := h) Measurable.of_discrete (by
    change (∫⁻ x, (h x : ℝ≥0∞) ∂Measure.dirac true) ≠ ∞; simp)
  simpa [m] using he.2.2.mp hac

-- A strictly positive constant preserves null sets of an arbitrary finite measure.
example (m : FiniteMeasure Bool) : (m : Measure Bool) ≪
    (m : Measure Bool).withDensity (fun _ ↦ (3 : ℝ≥0∞)) := by
  have he := m.withDensity_reverse_ac_iff_positive (h := fun _ ↦ (3 : ℝ≥0)) measurable_const
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
  exact he.2.2.mpr (ae_of_all _ fun _ ↦ by norm_num)
