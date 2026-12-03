/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics.EffectCompartment
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Plasma and interstitial-fluid exposure under passive exchange

When a drug is not eliminated in the tissue and moves between plasma and the interstitial fluid
(ISF) only by passive exchange at a constant rate $k_D > 0$, the ISF concentration obeys
$C_{ISF}' = k_D (C_P - C_{ISF})$, the equation of the effect compartment
(`MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment.effectConc`). From a drug-free
start it is the variation-of-constants convolution `effectConc kD 0 CP`, and when the plasma area
under the curve is finite the ISF area equals it (`isf_auc_eq_plasma_auc`).

The equation is asked for only outside a countable set of times, at which the plasma profile may
jump, as at the times of intravenous bolus doses; the ISF concentration is asked to be continuous.
A two-sided derivative at every time would rule such jumps out: $C_P$ would then be a derivative on
$(0, \infty)$, and a derivative has no jumps. The convolution formula comes from the fundamental
theorem of calculus for a function differentiable outside a countable set
(`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`), applied to $e^{k_D t} C_{ISF}(t)$;
it needs only the integrability of $C_P$. The equality of the areas is Mathlib's
`MeasureTheory.integral_posConvolution` (Fubini's theorem for a forward convolution) with the kernel
$k_D e^{-k_D t}$, whose integral over $(0, \infty)$ is $1$.

## References

* M. K. Erdal, T. E. Kippin, J. P. Hespanha and K. W. Plaxco, *Methods of estimating plasma
  pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial
  fluid drug concentrations*, Clin. Transl. Sci. 18 (2025), e70248, Eq. (1) and Theorem 1, with
  the proof of Theorem 1 in its Supporting Information, Eqs. (S13)–(S15).
-/

public section

open Real Set MeasureTheory
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment (effectConc effectConc_nonneg)

namespace Domains.Biology.Biophysics.InterstitialFluid

variable {kD : ℝ} {CP CISF : ℝ → ℝ} {S : Set ℝ}

/- Variation of constants: from a drug-free start, the solution is the effect-compartment
concentration, by the fundamental theorem of calculus for `exp (kD * t) * CISF t`, which is
differentiable outside the countable set `S`. -/
private theorem eq_effectConc_of_ode (hCP : ∀ T, 0 ≤ T → IntervalIntegrable CP volume 0 T)
    (hcont : ContinuousOn CISF (Ici 0)) (h0 : CISF 0 = 0) (hS : S.Countable)
    (hode : ∀ t, 0 < t → t ∉ S → HasDerivAt CISF (kD * (CP t - CISF t)) t) {T : ℝ}
    (hT : 0 ≤ T) :
    CISF T = effectConc kD 0 CP T := by
  have hC : ContinuousOn CISF (Icc 0 T) := hcont.mono Icc_subset_Ici_self
  have hu : ∀ s ∈ Ioo 0 T \ S, HasDerivAt (fun y => exp (kD * y) * CISF y)
      (exp (kD * s) * (kD * CP s)) s := by
    intro s hs
    have he : HasDerivAt (fun y => exp (kD * y)) (exp (kD * s) * kD) s := by
      simpa using ((hasDerivAt_id s).const_mul kD).exp
    exact (he.mul (hode s hs.1.1 hs.2)).congr_deriv (by ring)
  have hcu : ContinuousOn (fun y => exp (kD * y) * CISF y) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul hC
  have hiu : IntervalIntegrable (fun s => exp (kD * s) * (kD * CP s)) volume 0 T :=
    ((hCP T hT).const_mul kD).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le _ _ hT hS hcu hu hiu
  rw [h0, mul_zero, sub_zero] at hftc
  have hfactor : ∫ s in 0..T, exp (-kD * (T - s)) * (kD * CP s) =
      exp (-kD * T) * ∫ s in 0..T, exp (kD * s) * (kD * CP s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : exp (-kD * (T - s)) = exp (-kD * T) * exp (kD * s) := by
      rw [← exp_add]
      ring_nf
    rw [hexp]
    ring
  unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
  rw [zero_mul, zero_add, hfactor, hftc, ← mul_assoc, ← exp_add]
  simp

/- Integrating the equation from `0` to `T`: the exposure up to `T` in the interstitial fluid is
the plasma exposure minus `CISF T / kD`. -/
private theorem integral_eq_sub_of_ode (hkD : 0 < kD)
    (hCP : ∀ T, 0 ≤ T → IntervalIntegrable CP volume 0 T)
    (hcont : ContinuousOn CISF (Ici 0)) (h0 : CISF 0 = 0) (hS : S.Countable)
    (hode : ∀ t, 0 < t → t ∉ S → HasDerivAt CISF (kD * (CP t - CISF t)) t) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ t in 0..T, CISF t = (∫ t in 0..T, CP t) - CISF T / kD := by
  have hC : ContinuousOn CISF (Icc 0 T) := hcont.mono Icc_subset_Ici_self
  have hCi : IntervalIntegrable CISF volume 0 T := hC.intervalIntegrable_of_Icc hT
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le _ _ hT hS hC
    (fun s hs => hode s hs.1.1 hs.2) (((hCP T hT).sub hCi).const_mul kD)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hCP T hT) hCi, h0,
    sub_zero] at hftc
  have hkD' : kD ≠ 0 := hkD.ne'
  rw [← hftc]
  field_simp
  ring

/-- **Equality of plasma and interstitial-fluid AUC under passive exchange.** Let $k_D > 0$, let
the plasma concentration $C_P$ be nonnegative for $t \ge 0$ and integrable on $(0, \infty)$, so
that $AUC_{plasma} = \int_0^\infty C_P(t)\,dt$ is finite, and let the interstitial-fluid
concentration $C_{ISF}$ be continuous for $t \ge 0$, start drug-free, $C_{ISF}(0) = 0$, and have
derivative $k_D (C_P(t) - C_{ISF}(t))$ at every $t > 0$ outside a countable set $S$. On $S$ the
equation need not hold, so $C_P$ may jump there, as at dosing times. Then:

1. for $t \ge 0$, $C_{ISF}(t)$ is the effect-compartment concentration `effectConc kD 0 CP t`,
   that is, $C_{ISF}(t) = \int_0^t e^{-k_D (t - s)} k_D C_P(s)\,ds$, the convolution of $C_P$
   with the kernel $k_D e^{-k_D t}$;
2. $C_{ISF}(t) \ge 0$ for $t \ge 0$;
3. for $T \ge 0$, the exposures up to $T$ satisfy
   $\int_0^T C_{ISF}(t)\,dt = \int_0^T C_P(t)\,dt - C_{ISF}(T)/k_D$, so the exposure in the
   interstitial fluid trails the plasma exposure by $C_{ISF}(T)/k_D$;
4. $C_{ISF}$ is integrable on $(0, \infty)$, and
   $AUC_{ISF} = \int_0^\infty C_{ISF}(t)\,dt = AUC_{plasma}$, a total that does not depend on
   $k_D$.

Source: M. K. Erdal, T. E. Kippin, J. P. Hespanha and K. W. Plaxco, *Methods of estimating plasma
pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial
fluid drug concentrations*, Clin. Transl. Sci. 18 (2025), e70248: Eq. (1) and Theorem 1 (item 4),
proved in its Supporting Information through the variation-of-constants formula (S14), with its
upper limit read as $t$ (item 1), and an exchange of the order of integration (S15). Item 2
follows from item 1, and item 3 from integrating Eq. (1) from $0$ to $T$. -/
theorem isf_auc_eq_plasma_auc (hkD : 0 < kD) (hCP : ∀ t, 0 ≤ t → 0 ≤ CP t)
    (hAUC : IntegrableOn CP (Ioi 0)) (hcont : ContinuousOn CISF (Ici 0)) (h0 : CISF 0 = 0)
    (hS : S.Countable) (hode : ∀ t, 0 < t → t ∉ S → HasDerivAt CISF (kD * (CP t - CISF t)) t) :
    (∀ t, 0 ≤ t → CISF t = effectConc kD 0 CP t) ∧
    (∀ t, 0 ≤ t → 0 ≤ CISF t) ∧
    (∀ T, 0 ≤ T → ∫ t in 0..T, CISF t = (∫ t in 0..T, CP t) - CISF T / kD) ∧
    IntegrableOn CISF (Ioi 0) ∧
    ∫ t in Ioi 0, CISF t = ∫ t in Ioi 0, CP t := by
  have hCPi : ∀ T, 0 ≤ T → IntervalIntegrable CP volume 0 T := fun T hT =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hAUC.mono_set Ioc_subset_Ioi_self)
  have hconv : ∀ t, 0 ≤ t → CISF t = effectConc kD 0 CP t := fun t ht =>
    eq_effectConc_of_ode hCPi hcont h0 hS hode ht
  -- The kernel `kD * exp (-kD * τ)` is integrable on `(0, ∞)` with integral `1`.
  have hg : IntegrableOn (fun τ : ℝ => kD * exp (-kD * τ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hkD).const_mul kD
  have hg1 : ∫ τ in Ioi 0, kD * exp (-kD * τ) = 1 := by
    have hkD' : kD ≠ 0 := hkD.ne'
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hkD), mul_zero, exp_zero]
    field_simp
  -- On `(0, ∞)` the solution is Mathlib's forward convolution of `CP` with the kernel.
  have heq : EqOn CISF (fun x => ∫ t in 0..x, ContinuousLinearMap.mul ℝ ℝ (CP t)
      ((fun τ : ℝ => kD * exp (-kD * τ)) (x - t))) (Ioi 0) := by
    intro x hx
    rw [hconv x (le_of_lt hx)]
    unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
    rw [zero_mul, zero_add]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ContinuousLinearMap.mul_apply']
    ring
  have hint : IntegrableOn CISF (Ioi 0) := by
    have h := integrable_posConvolution hAUC hg (ContinuousLinearMap.mul ℝ ℝ)
    rw [posConvolution, integrable_indicator_iff measurableSet_Ioi] at h
    exact h.congr_fun heq.symm measurableSet_Ioi
  refine ⟨hconv, fun t ht => (hconv t ht).symm ▸ effectConc_nonneg hkD le_rfl ht
    (fun s hs => hCP s hs.1), fun T hT => integral_eq_sub_of_ode hkD hCPi hcont h0 hS hode hT,
    hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_posConvolution hAUC hg (ContinuousLinearMap.mul ℝ ℝ),
    ContinuousLinearMap.mul_apply', hg1, mul_one]

end Domains.Biology.Biophysics.InterstitialFluid
