/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.InterstitialFluid.AUCEquality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Tests: the plasma and interstitial-fluid AUC equality on the plasma decay `exp (-t)` and on a
unit pulse, which jumps at `t = 1`; both have plasma AUC `1`. -/

namespace DomainsTest.Biology.Biophysics.InterstitialFluid.AUCEquality

open Real Set Filter Topology MeasureTheory
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment
open Domains.Biology.Biophysics.InterstitialFluid

-- The plasma decay `exp (-t)` is integrable on `(0, ∞)`.
private theorem expDecay_integrableOn : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) := by
  simpa using exp_neg_integrableOn_Ioi 0 one_pos

-- A unit pulse of plasma concentration: `1` before `t = 1` and `0` from then on.
private noncomputable def pulse (t : ℝ) : ℝ := if t < 1 then 1 else 0

-- The drug-free interstitial-fluid response to the pulse at exchange rate `kD`.
private noncomputable def pulseResponse (kD t : ℝ) : ℝ :=
  if t ≤ 1 then 1 - exp (-(kD * t)) else (1 - exp (-kD)) * exp (-(kD * (t - 1)))

/-- At every exchange rate `kD > 0`, the drug-free effect-compartment solution driven by
`exp (-t)` satisfies the hypotheses with no exceptional time, so its AUC is the plasma AUC `1`. -/
example {kD : ℝ} (hkD : 0 < kD) :
    ∫ t in Ioi 0, effectConc kD 0 (fun s => exp (-s)) t = 1 := by
  have hc : Continuous (fun s : ℝ => exp (-s)) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (effectConc kD 0 (fun s => exp (-s)))
      (kD * (exp (-t) - effectConc kD 0 (fun s => exp (-s)) t)) t :=
    hasDerivAt_effectConc (fun a b => hc.intervalIntegrable a b) hc.continuousAt
  rw [(isf_auc_eq_plasma_auc hkD (fun t _ => (exp_pos (-t)).le) expDecay_integrableOn
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (effectConc_zero kD 0 _) countable_empty
    (fun t _ _ => hd t)).2.2.2.2, integral_exp_neg_Ioi_zero]

/-- The closed form `2 (exp (-t) - exp (-2t))` solves the exchange equation with `kD = 2` from a
drug-free start: it is the effect-compartment concentration, it stays nonnegative, and its AUC
is `1`. -/
example :
    (∀ t, 0 ≤ t → 2 * (exp (-t) - exp (-(2 * t))) = effectConc 2 0 (fun s => exp (-s)) t) ∧
    (∀ t, 0 ≤ t → 0 ≤ 2 * (exp (-t) - exp (-(2 * t)))) ∧
    ∫ t in Ioi 0, 2 * (exp (-t) - exp (-(2 * t))) = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => 2 * (exp (-s) - exp (-(2 * s))))
      (2 * (exp (-t) - 2 * (exp (-t) - exp (-(2 * t))))) t := by
    have h1 : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ => exp (-(2 * s))) (exp (-(2 * t)) * (-(2 * 1))) t :=
      ((hasDerivAt_id t).const_mul 2).neg.exp
    exact ((h1.sub h2).const_mul 2).congr_deriv (by ring)
  obtain ⟨h1, h2, -, -, h5⟩ := isf_auc_eq_plasma_auc two_pos (fun t _ => (exp_pos (-t)).le)
    expDecay_integrableOn (Continuous.continuousOn (by fun_prop)) (by simp) countable_empty
    (fun t _ _ => hd t)
  exact ⟨h1, h2, h5.trans integral_exp_neg_Ioi_zero⟩

/-- The unit pulse jumps at `t = 1`, where its response has no derivative. Taking that one time
as the exceptional set, at every exchange rate `kD > 0` the closed-form response is the
effect-compartment concentration driven by the pulse, and its AUC is the plasma AUC `1`. -/
example {kD : ℝ} (hkD : 0 < kD) :
    (∀ t, 0 ≤ t → pulseResponse kD t = effectConc kD 0 pulse t) ∧
    ∫ t in Ioi 0, pulseResponse kD t = 1 := by
  have hind : pulse = (Iio 1).indicator (fun _ => 1) := by
    ext t
    simp [pulse, indicator, mem_Iio]
  have hAUC : IntegrableOn pulse (Ioi 0) := by
    rw [hind, ← integrable_indicator_iff measurableSet_Ioi, indicator_indicator, Ioi_inter_Iio,
      integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hAUC1 : ∫ t in Ioi 0, pulse t = 1 := by
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one, smul_eq_mul, mul_one, sub_zero]
  have hcont : Continuous (pulseResponse kD) := by
    unfold pulseResponse
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    simp
  have hd : ∀ t, 0 < t → t ∉ ({1} : Set ℝ) →
      HasDerivAt (pulseResponse kD) (kD * (pulse t - pulseResponse kD t)) t := by
    intro t _ ht1
    have hne : t ≠ 1 := fun h => ht1 (mem_singleton_iff.mpr h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : pulseResponse kD =ᶠ[𝓝 t] fun s => 1 - exp (-(kD * s)) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hs' : s ≤ 1 := le_of_lt hs
        simp [pulseResponse, hs']
      have h : HasDerivAt (fun s => 1 - exp (-(kD * s))) (-(exp (-(kD * t)) * -(kD * 1))) t :=
        (((hasDerivAt_id' t).const_mul kD).neg.exp).const_sub 1
      refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
      simp only [pulse, pulseResponse, hlt, le_of_lt hlt, reduceIte]
      ring
    · have heq : pulseResponse kD =ᶠ[𝓝 t] fun s => (1 - exp (-kD)) * exp (-(kD * (s - 1))) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have hs' : ¬ s ≤ 1 := not_le.mpr hs
        simp [pulseResponse, hs']
      have h : HasDerivAt (fun s => (1 - exp (-kD)) * exp (-(kD * (s - 1))))
          ((1 - exp (-kD)) * (exp (-(kD * (t - 1))) * -(kD * 1))) t :=
        ((((hasDerivAt_id' t).sub_const 1).const_mul kD).neg.exp).const_mul (1 - exp (-kD))
      refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
      have h1 : ¬ t < 1 := not_lt.mpr hgt.le
      have h2 : ¬ t ≤ 1 := not_le.mpr hgt
      simp only [pulse, pulseResponse, h1, h2, reduceIte]
      ring
  obtain ⟨h1, -, -, -, h5⟩ := isf_auc_eq_plasma_auc hkD
    (fun t _ => by unfold pulse; split_ifs <;> norm_num) hAUC hcont.continuousOn
    (by simp [pulseResponse]) (countable_singleton 1) hd
  exact ⟨h1, h5.trans hAUC1⟩

end DomainsTest.Biology.Biophysics.InterstitialFluid.AUCEquality
