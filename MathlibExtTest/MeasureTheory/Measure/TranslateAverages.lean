/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.TranslateAverages

open Set Filter MeasureTheory
open scoped CompactlySupported

-- Forward: the average for an identified point mass is translation by that particular point.
example (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) (hμ : μ = Measure.dirac a)
    (f : C_c(ℝ, ℝ)) : (fun x ↦ ∫ t, f (x + t) ∂μ) =ᵐ[volume] fun x ↦ f (x + a) := by
  simpa using (Measure.eq_iff_ae_translate_averages _ _).mp hμ f

-- Reverse: translating by one is detectable. Some compactly supported test has unequal
-- averages on a set of positive Lebesgue measure.
example : ∃ f : C_c(ℝ, ℝ), ¬((fun x ↦ ∫ t, f (x + t) ∂Measure.dirac (1 : ℝ)) =ᵐ[volume]
    fun x ↦ ∫ t, f (x + t) ∂Measure.dirac (0 : ℝ)) := by
  by_contra! h
  have he := (Measure.eq_iff_ae_translate_averages _ _).mpr h
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) he
  norm_num at h0

-- The Dirac mass at zero satisfies the exercise hypothesis for every representative.
example : (Measure.dirac (0 : ℝ)) {0} = 1 := by
  apply Measure.mass_zero_eq_one_of_ae_translate_identity
  intro f _ _
  filter_upwards with x
  simp

-- Zero measure cannot fix all bounded integrable functions in Lebesgue-almost-everywhere sense.
example : ¬∀ f : ℝ → ℝ, (∃ B : ℝ, ∀ x, |f x| ≤ B) → Integrable f volume →
    f =ᵐ[volume] fun x ↦ ∫ t, f (x + t) ∂(0 : Measure ℝ) := by
  intro h
  simpa using Measure.mass_zero_eq_one_of_ae_translate_identity 0 h
