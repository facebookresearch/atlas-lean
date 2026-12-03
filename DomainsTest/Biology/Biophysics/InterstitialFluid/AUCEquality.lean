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

/-! Tests: the plasma and interstitial-fluid AUC equality on the plasma decay `exp (-t)`, whose
plasma AUC is `1`. -/

namespace DomainsTest.Biology.Biophysics.InterstitialFluid.AUCEquality

open Real Set MeasureTheory
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment
open Domains.Biology.Biophysics.InterstitialFluid

/-- The plasma decay `exp (-t)` is integrable on `(0, ∞)`. -/
example : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) := by
  simpa using exp_neg_integrableOn_Ioi 0 one_pos

/-- At every exchange rate `kD > 0`, the drug-free effect-compartment solution driven by
`exp (-t)` satisfies the hypotheses, so its AUC is the plasma AUC `1`. -/
example {kD : ℝ} (hkD : 0 < kD) :
    ∫ t in Ioi 0, effectConc kD 0 (fun s => exp (-s)) t = 1 := by
  have hc : Continuous (fun s : ℝ => exp (-s)) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (effectConc kD 0 (fun s => exp (-s)))
      (kD * (exp (-t) - effectConc kD 0 (fun s => exp (-s)) t)) t :=
    hasDerivAt_effectConc (fun a b => hc.intervalIntegrable a b) hc.continuousAt
  have hAUC : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  rw [(isf_auc_eq_plasma_auc hkD (fun t _ => (exp_pos (-t)).le) hAUC
    (hd 0).continuousAt.continuousWithinAt (effectConc_zero kD 0 _)
    (fun t _ => hd t)).2.2.2.2, integral_exp_neg_Ioi_zero]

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
  have hAUC : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  obtain ⟨h1, h2, -, -, h5⟩ := isf_auc_eq_plasma_auc two_pos (fun t _ => (exp_pos (-t)).le) hAUC
    (Continuous.continuousWithinAt (by fun_prop)) (by simp) (fun t _ => hd t)
  exact ⟨h1, h2, h5.trans integral_exp_neg_Ioi_zero⟩

end DomainsTest.Biology.Biophysics.InterstitialFluid.AUCEquality
