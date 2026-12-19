/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.MarkovEquality

open MeasureTheory Set Filter
open scoped ENNReal

-- At the zero threshold equality forces the integrand to vanish almost everywhere.
example (f : Bool → ℝ≥0∞) (hf : AEMeasurable f Measure.count)
    (hi : (∫⁻ x, f x ∂Measure.count) ≠ ∞)
    (he : 0 * Measure.count {x | 0 ≤ f x} = ∫⁻ x, f x ∂Measure.count) :
    ∀ᵐ x ∂Measure.count, f x = 0 := by
  have h := (markov_mul_eq_iff_ae_two_values hf hi 0).mp he
  exact h.mono fun _ hx ↦ hx.elim id id

-- At an infinite threshold the zero integrand still attains the multiplicative bound.
example : ∞ * Measure.dirac () {_x : Unit | (∞ : ℝ≥0∞) ≤ 0} =
    ∫⁻ _ : Unit, (0 : ℝ≥0∞) ∂Measure.dirac () :=
  (markov_mul_eq_iff_ae_two_values (μ := Measure.dirac ()) (f := fun _ ↦ 0)
    aemeasurable_const (by simp) ∞).mpr (ae_of_all _ fun _ ↦ Or.inl rfl)

-- Equality in the real-valued bound identifies both possible absolute values.
example (h : Bool → ℝ) (hi : Integrable h Measure.count)
    (he : Measure.count {x | 3 ≤ |h x|} = ENNReal.ofReal ((∫ x, |h x| ∂Measure.count) / 3)) :
    ∀ᵐ x ∂Measure.count, |h x| = 0 ∨ |h x| = 3 :=
  (markov_eq_iff_ae_abs_zero_or_eq hi (by norm_num : (0 : ℝ) < 3)).mp he

-- A negative constant on a probability space supplies the converse and a unique sharp threshold.
private abbrev charge (_ : Unit) : ℝ := -2
private noncomputable abbrev atom := Measure.dirac ()

example : atom {x | 2 ≤ |charge x|} = ENNReal.ofReal ((∫ x, |charge x| ∂atom) / 2) :=
  (markov_eq_iff_ae_abs_zero_or_eq (h := charge) (μ := atom) (integrable_const _) (by norm_num)).mpr
    (ae_of_all _ fun _ ↦ Or.inr (by norm_num [charge]))

example {d : ℝ} (hd : 0 < d)
    (he : atom {x | d ≤ |charge x|} = ENNReal.ofReal ((∫ x, |charge x| ∂atom) / d)) : d = 2 := by
  have hp : 0 < ∫ x, |charge x| ∂atom := by norm_num [charge, atom]
  have hs := subsingleton_markov_equality_thresholds (h := charge) (integrable_const _) hp
  apply hs ⟨hd, he⟩
  refine ⟨by norm_num, (markov_eq_iff_ae_abs_zero_or_eq (h := charge) (μ := atom)
    (integrable_const _) (by norm_num)).mpr ?_⟩
  exact ae_of_all _ fun _ ↦ Or.inr (by norm_num [charge])
