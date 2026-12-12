/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.JosephsonPhaseEquations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Complex Real
open WantedExt.Physics (josephson_phase_equations)

private noncomputable def interval : Set ℝ := Ioo 0 (Real.pi / 2)

private lemma cos_pos_on {t : ℝ} (ht : t ∈ interval) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) ht.1, ht.2⟩

private lemma sin_pos_on {t : ℝ} (ht : t ∈ interval) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self Real.pi_pos))

-- Unit coupling at zero bias transfers density from channel 1 to channel 2.
example :
    (∃ c : ℝ, ∀ t ∈ interval, Real.cos t ^ 2 + Real.sin t ^ 2 = c) ∧
    derivWithin (fun t => Real.cos t ^ 2) interval (Real.pi / 4) = -1 ∧
    derivWithin (fun t => Real.sin t ^ 2) interval (Real.pi / 4) = 1 ∧
    derivWithin (fun _ : ℝ => -(Real.pi / 2) - 0) interval (Real.pi / 4) = 0 := by
  have h := josephson_phase_equations (K := 1) zero_lt_one interval ordConnected_Ioo
    (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const
    (fun t => Real.cos t ^ 2) (fun t => Real.sin t ^ 2) (fun _ => 0) (fun _ => -(Real.pi / 2))
    (Real.contDiff_cos.pow 2).contDiffOn (Real.contDiff_sin.pow 2).contDiffOn
    contDiffOn_const contDiffOn_const
    (fun _ ht => pow_pos (cos_pos_on ht) _) (fun _ ht => pow_pos (sin_pos_on ht) _)
  have hpolar := h.1.mp (by
    dsimp only
    intro t ht
    have hphase : Complex.exp ((↑(-(Real.pi / 2)) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    have hψ₁ (x : ℝ) (hx : x ∈ interval) :
        (↑(Real.sqrt (Real.cos x ^ 2)) : ℂ) * exp ((↑(0 : ℝ) : ℂ) * Complex.I) =
          ↑(Real.cos x) := by simp [Real.sqrt_sq (cos_pos_on hx).le]
    have hψ₂ (x : ℝ) (hx : x ∈ interval) :
        (↑(Real.sqrt (Real.sin x ^ 2)) : ℂ) * exp ((↑(-(Real.pi / 2)) : ℂ) * Complex.I) =
          ↑(Real.sin x) * (-Complex.I) := by rw [Real.sqrt_sq (sin_pos_on hx).le, hphase]
    have hcos : HasDerivAt (fun x => (↑(Real.cos x) : ℂ)) (↑(-Real.sin t)) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
    have hsin : HasDerivAt (fun x => (↑(Real.sin x) : ℂ)) (↑(Real.cos t)) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
    have hu : UniqueDiffWithinAt ℝ interval t := isOpen_Ioo.uniqueDiffWithinAt ht
    rw [(hcos.hasDerivWithinAt.congr hψ₁ (hψ₁ t ht)).derivWithin hu,
      ((hsin.mul_const (-Complex.I)).hasDerivWithinAt.congr hψ₂ (hψ₂ t ht)).derivWithin hu,
      hψ₁ t ht, hψ₂ t ht]
    constructor
    · simp [mul_comm]
    · simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, zero_mul, one_mul, mul_neg]
      rw [mul_left_comm Complex.I, Complex.I_mul_I, mul_neg_one, neg_neg, neg_zero, zero_add])
  have hquarter : Real.pi / 4 ∈ interval :=
    ⟨by positivity, by dsimp only [interval] at *; linarith [Real.pi_pos]⟩
  have hroot : Real.sqrt ((Real.cos (Real.pi / 4)) ^ 2 * (Real.sin (Real.pi / 4)) ^ 2) = 1 / 2 := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (cos_pos_on hquarter).le,
      Real.sqrt_sq (sin_pos_on hquarter).le, Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  obtain ⟨h₁, h₂, _, _⟩ := hpolar _ hquarter
  dsimp only at h₁ h₂
  rw [hroot] at h₁ h₂
  norm_num [Real.sin_neg, Real.sin_pi_div_two] at h₁ h₂
  obtain ⟨hconst, hδ⟩ := h.2 hpolar
  refine ⟨hconst, h₁, h₂, ?_⟩
  have hequal : Real.cos (Real.pi / 4) ^ 2 = Real.sin (Real.pi / 4) ^ 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  simpa only [sub_self, zero_div] using (hδ _ hquarter).2 hequal

-- A singleton permits nonzero coupling with the potential cancelling it exactly.
example : ∃ c : ℝ, ∀ t ∈ ({0} : Set ℝ), (1 : ℝ) + 1 = c := by
  have h := josephson_phase_equations (K := 1) zero_lt_one ({0} : Set ℝ) ordConnected_singleton
    (fun _ => -1) (fun _ => -1) continuousOn_const continuousOn_const
    (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
    (fun _ _ => zero_lt_one) (fun _ _ => zero_lt_one)
  have hphase := h.1.mp (by simp)
  exact (h.2 hphase).1
