/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Minute ventilation and alveolar ventilation -/

@[expose] public section

namespace Domains.Biology.Physiology.MinuteAlveolarVentilation

/-- Expired minute ventilation `VE = VT * f`: expired tidal volume per breath times respiratory
rate. -/
noncomputable def minuteVentilation (VT f : ℝ) : ℝ := VT * f

/-- Dead-space ventilation `VDot = VD * f`: physiological dead space per breath times respiratory
rate. -/
noncomputable def deadSpaceVentilation (VD f : ℝ) : ℝ := VD * f

/-- Expired alveolar ventilation `VA = (VT - VD) * f`: tidal volume minus physiological dead
space, per breath, times respiratory rate. -/
noncomputable def alveolarVentilation (VT VD f : ℝ) : ℝ := (VT - VD) * f

/-- Let a subject breathe with expired tidal volume `VT` per breath and respiratory rate `f > 0`
(breaths per minute), and let `VD` with `0 ≤ VD ≤ VT` be the physiological dead space per breath:
the anatomical dead space of the conducting airways together with the alveolar dead space of
alveoli that do not take part in gas exchange. All volumes are measured under the same conditions.
With expired minute ventilation `VE = VT * f`, dead-space ventilation `VDot = VD * f` and expired
alveolar ventilation `VA = (VT - VD) * f`, we have `VE = VA + VDot` and `0 ≤ VA ≤ VE`. At fixed
minute ventilation and respiratory rate, a larger per-breath dead space leaves less alveolar
ventilation.

Sources: J. G. Betts et al., _Anatomy and Physiology 2e_, OpenStax, 2022, Section 22.3, The Process
of Breathing, "Respiratory Volumes and Capacities" and "Respiratory Rate and Control of
Ventilation", https://openstax.org/books/anatomy-and-physiology-2e/pages/22-3-the-process-of-breathing;
E. Williams, T. Dassios, P. Dixon and A. Greenough, "Physiological dead space and alveolar
ventilation in ventilated infants", _Pediatric Research_ 91(1) (2022), 218–222,
https://doi.org/10.1038/s41390-021-01388-8, open-access text at
https://pmc.ncbi.nlm.nih.gov/articles/PMC7891488/, Methods. -/
theorem minute_alveolar_ventilation (VT VD f : ℝ) (hf : 0 < f)
    (hD0 : 0 ≤ VD) (hD : VD ≤ VT) :
    minuteVentilation VT f = alveolarVentilation VT VD f + deadSpaceVentilation VD f ∧
      0 ≤ alveolarVentilation VT VD f ∧
      alveolarVentilation VT VD f ≤ minuteVentilation VT f ∧
      ∀ VD₁ VD₂ : ℝ, 0 ≤ VD₁ → VD₁ < VD₂ → VD₂ ≤ VT →
        alveolarVentilation VT VD₂ f < alveolarVentilation VT VD₁ f := by
  unfold minuteVentilation alveolarVentilation deadSpaceVentilation
  refine ⟨by ring, mul_nonneg (sub_nonneg.mpr hD) hf.le,
    mul_le_mul_of_nonneg_right (by linarith) hf.le, fun VD₁ VD₂ _ h12 _ => ?_⟩
  exact mul_lt_mul_of_pos_right (by linarith) hf

end Domains.Biology.Physiology.MinuteAlveolarVentilation
