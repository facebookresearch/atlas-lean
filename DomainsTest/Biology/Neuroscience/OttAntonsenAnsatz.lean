/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OttAntonsenAnsatz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Complex Set
open WantedExt.Biology.Neuroscience.OttAntonsenWanted
open Domains.Biology.Neuroscience.OttAntonsenAnsatz

-- At w = -i, F = 2, α = 1/2, the forcing contributes 3/4 and the damping -1/2.
example : ansatzField 0 (-I) 2 (1 / 2) = (1 / 4 : ℂ) := by
  rw [ansatzField_eq_damping_add]
  simp only [neg_im, I_im, ofReal_neg, ofReal_one, neg_re, I_re, neg_zero, sub_zero,
    ofReal_zero, mul_zero, map_ofNat]
  ring

-- At the real frequency w = -5, rotation cancels the drive at α = i/2. The constant
-- trajectory has derivative zero, including within [0, ∞) at the initial time.
example (t : ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ I / 2) (ansatzField 0 (-5) 4 (I / 2)) (Ici 0) t := by
  have hI : I ^ 2 = (-1 : ℂ) := by rw [pow_two, I_mul_I]
  have hf : ansatzField 0 (-5) 4 (I / 2) = 0 := by
    rw [ansatzField_eq_damping_add]
    norm_num [div_pow, hI, mul_assoc]
    ring_nf
    norm_num [hI, map_ofNat]
  rw [hf]
  exact (hasDerivAt_const t (I / 2)).hasDerivWithinAt

private theorem zero_forcing_field (z : ℂ) : ansatzField 0 (-I) 0 z = -z := by
  rw [ansatzField_eq_damping_add]
  simp

-- Independent solution: when w = -i and F = 0, an initial value of 1/2 decays as e^(-t)/2.
-- Compute the derivative and disk bound directly. For uniqueness, e^t times any solution
-- has zero derivative on every compact interval [0,T], so is constant there.
private theorem half_exp_decay :
    let α : ℝ → ℂ := fun t ↦ (Real.exp (-t) / 2 : ℝ)
    α 0 = 1 / 2 ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt α (ansatzField 0 (-I) 0 (α t)) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → ‖α t‖ < 1) ∧
      ∀ β : ℝ → ℂ, β 0 = 1 / 2 →
        (∀ t, 0 ≤ t → HasDerivWithinAt β (ansatzField 0 (-I) 0 (β t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → β t = α t := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro t _
    rw [zero_forcing_field]
    have h := (((hasDerivAt_id' t).neg.exp).div_const 2).ofReal_comp
    simpa only [Pi.neg_apply, neg_div, mul_neg, mul_one, Complex.ofReal_neg] using
      h.hasDerivWithinAt
  · intro t ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact (div_le_div_of_nonneg_right he (by norm_num : 0 ≤ (2 : ℝ))).trans_lt (by norm_num)
  · intro β hβ₀ hβ T hT
    let q : ℝ → ℂ := fun t ↦ (Real.exp t : ℂ) * β t
    have hβ' (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt β (-β t) (Ici 0) t := by
      simpa only [zero_forcing_field] using hβ t ht
    have hq (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt q 0 (Ici 0) t := by
      convert ((Real.hasDerivAt_exp t).ofReal_comp.hasDerivWithinAt.mul (hβ' t ht)) using 1
      ring
    have hqT : q T = q 0 := constant_of_has_deriv_right_zero
      (fun t ht ↦ ((hq t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun t ht ↦ (hq t ht.1).mono (Ici_subset_Ici.mpr ht.1)) T ⟨hT, le_rfl⟩
    have hcancel : (Real.exp T : ℂ) * ((Real.exp (-T) / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      push_cast
      rfl
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero T)) ?_
    rw [hcancel]
    simpa only [q, hβ₀, Real.exp_zero, Complex.ofReal_one, one_mul] using hqT

-- Client example: the theorem's unique forward solution agrees with the explicit reference curve.
example : ∃ α : ℝ → ℂ,
    α 0 = 1 / 2 ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt α (ansatzField 0 (-I) 0 (α t)) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → ‖α t‖ < 1) ∧
      ∀ t, 0 ≤ t → α t = (Real.exp (-t) / 2 : ℝ) := by
  have hi : (-I : ℂ).im ≤ 0 := by simp
  have h₀ : ‖(1 / 2 : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  obtain ⟨α, hα₀, hα, hdisk, huniq⟩ :=
    exists_unique_ansatz_solution 0 0 0 (fun _ ↦ 0) continuous_const (-I) (1 / 2) hi h₀
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hα huniq
  exact ⟨α, hα₀, hα, hdisk, fun t ht ↦
    (huniq (fun s : ℝ ↦ (↑(Real.exp (-s) / 2) : ℂ))
      half_exp_decay.1 half_exp_decay.2.1 t ht).symm⟩
