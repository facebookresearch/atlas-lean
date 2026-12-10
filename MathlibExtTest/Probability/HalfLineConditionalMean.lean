/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HalfLineConditionalMean
import MathlibExt.MeasureTheory.Measure.LebesgueIntervalSupport
import Mathlib.Tactic.NormNum

/-! # Tests for conditional means on half-lines and the support of Lebesgue measure on an interval

Lebesgue measure on `[0, 1]` meets every hypothesis of the lemmas: it is finite, the identity is
integrable for it, and the half-lines used below have positive measure. -/

open MeasureTheory Set

namespace MathlibExtTest.HalfLineConditionalMean

open MathlibExt.Probability

-- Lebesgue measure on `[0, 1]`.
private noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsFiniteMeasure unif := ⟨by simp [unif, Real.volume_Icc]⟩

private theorem integrableOn_unif (s : Set ℝ) : IntegrableOn (fun x : ℝ => x) s unif :=
  (continuous_id.integrableOn_Icc : IntegrableOn (fun x : ℝ => x) (Icc 0 1) volume).integrableOn

-- `(a, b) ⊆ [0, 1]` with `a < b` has positive measure, and so has every set containing it.
private theorem unif_pos {s : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : Ioo a b ⊆ s) : 0 < unif s := by
  have hsub : Ioo a b ⊆ toMeasurable unif s ∩ Icc 0 1 := fun x hx =>
    ⟨subset_toMeasurable unif s (hs hx), ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [← measure_toMeasurable, Measure.restrict_apply (measurableSet_toMeasurable unif s)]
  exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using hab) (measure_mono hsub)

example : (∫ x in Iic (1 / 4 : ℝ), x ∂unif) / unif.real (Iic (1 / 4)) ≤
    (∫ x in Iic (1 / 2 : ℝ), x ∂unif) / unif.real (Iic (1 / 2)) :=
  condMean_Iic_mono (by norm_num) (unif_pos (le_refl 0) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) fun _ hx => hx.2.le) (integrableOn_unif _)

example : (∫ x in Ici (1 / 4 : ℝ), x ∂unif) / unif.real (Ici (1 / 4)) ≤
    (∫ x in Ici (1 / 2 : ℝ), x ∂unif) / unif.real (Ici (1 / 2)) :=
  condMean_Ici_mono (by norm_num) (unif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl fun _ hx => hx.1.le) (integrableOn_unif _)

example : ∫ x in Iio (1 / 2 : ℝ), x ∂unif < 1 / 2 * unif.real (Iio (1 / 2)) :=
  setIntegral_Iio_id_lt_mul (integrableOn_unif _)
    (unif_pos (le_refl 0) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) fun _ hx => hx.2)

example : 1 / 2 * unif.real (Ioi (1 / 2)) < ∫ x in Ioi (1 / 2 : ℝ), x ∂unif :=
  mul_lt_setIntegral_Ioi_id (integrableOn_unif _)
    (unif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
      fun _ hx => hx.1)

-- Lebesgue measure on `[-1, 2]` has support `[-1, 2]`: `2` is in it and `3` is not.
example : (2 : ℝ) ∈ ((volume : Measure ℝ).restrict (Icc (-1) 2)).support ∧
    (3 : ℝ) ∉ ((volume : Measure ℝ).restrict (Icc (-1) 2)).support := by
  rw [MathlibExt.MeasureTheory.support_volume_restrict_Icc (by norm_num)]
  norm_num

end MathlibExtTest.HalfLineConditionalMean
