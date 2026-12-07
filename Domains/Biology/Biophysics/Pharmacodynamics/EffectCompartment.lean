/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Domains.Biology.Dynamics.FeedForwardLoop
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Effect-compartment lag model

The effect concentration is the canonical relaxation
(variation-of-constants) solution with production `ke0 * Cp`:
it solves the lag equation `Ce' = ke0 * (Cp - Ce)`, starts at
`Ce0`, and stays nonnegative for nonnegative input. From
`Ce0 = 0` it agrees, for `t ≥ 0`, with every function that is
continuous there, starts at `0` and solves the lag equation at
every `t > 0` outside a countable set, when `Cp` is integrable on
each `[0, T]` (`eq_effectConc_of_ode`).

## References

* The effect-compartment model with first-order equilibration
  `Ce' = ke0 * (Cp - Ce)` is the model of Sheiner, Stanski,
  Vozeh, Miller, and Ham, *Simultaneous modeling of
  pharmacokinetics and pharmacodynamics: application to
  d-tubocurarine*, Clin. Pharmacol. Ther. 25 (1979) 358-371.
-/

@[expose] public section

open Real MeasureTheory

namespace MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment

/-- The effect-compartment concentration with lag rate `ke0`, plasma input `Cp`, and initial effect
`Ce0`, as the canonical relaxation solution
`Ce0 * exp (-ke0 * t) + ∫ s in 0..t, exp (-ke0 * (t - s)) * (ke0 * Cp s)`. The integral is oriented
for `t < 0` and is `0` when the integrand is not integrable on the interval. The intended domain is
`ke0 > 0`, `Ce0 ≥ 0`, `Cp ≥ 0` and `t ≥ 0`. -/
noncomputable def effectConc (ke0 Ce0 : ℝ) (Cp : ℝ → ℝ) (t : ℝ) : ℝ :=
  MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation ke0 (fun s => ke0 * Cp s) Ce0 t

/-- **Initial effect.** At time zero the effect is `Ce0`. -/
theorem effectConc_zero (ke0 Ce0 : ℝ) (Cp : ℝ → ℝ) :
    effectConc ke0 Ce0 Cp 0 = Ce0 := by
  unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
  simp [intervalIntegral.integral_same]

/-- **The lag equation.** If the plasma input is integrable on every bounded interval and continuous
at `t`, the effect solves `Ce' = ke0 * (Cp - Ce)` at `t`. -/
theorem hasDerivAt_effectConc {ke0 Ce0 t : ℝ} {Cp : ℝ → ℝ}
    (hCp : ∀ a b, IntervalIntegrable Cp MeasureTheory.volume a b)
    (ht : ContinuousAt Cp t) :
    HasDerivAt (effectConc ke0 Ce0 Cp) (ke0 * (Cp t - effectConc ke0 Ce0 Cp t)) t := by
  have h := MathlibExt.Biology.Dynamics.FeedForwardLoop.hasDerivAt_relaxation
    (α := ke0) (P := fun s => ke0 * Cp s) Ce0
    (fun a b => IntervalIntegrable.const_mul (hCp a b) ke0)
    (ContinuousAt.const_mul ht ke0)
  have h2 : effectConc ke0 Ce0 Cp =
      MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation ke0 (fun s => ke0 * Cp s) Ce0 := rfl
  rw [h2]
  convert h using 1
  ring

-- Uniqueness from a zero start: a function `Ce` that is continuous for `t ≥ 0`, has `Ce 0 = 0` and
-- solves `Ce' = ke0 * (Cp - Ce)` at every `t > 0` outside a countable set `S` is the effect
-- concentration with initial effect `0` for `t ≥ 0`, when `Cp` is integrable on each `[0, T]`. The
-- proof is the fundamental theorem of calculus for `exp (ke0 * t) * Ce t`, which is differentiable
-- outside `S`.
theorem eq_effectConc_of_ode {ke0 : ℝ} {Cp Ce : ℝ → ℝ} {S : Set ℝ}
    (hCp : ∀ T, 0 ≤ T → IntervalIntegrable Cp volume 0 T)
    (hcont : ContinuousOn Ce (Set.Ici 0)) (h0 : Ce 0 = 0) (hS : S.Countable)
    (hode : ∀ t, 0 < t → t ∉ S → HasDerivAt Ce (ke0 * (Cp t - Ce t)) t) {T : ℝ}
    (hT : 0 ≤ T) :
    Ce T = effectConc ke0 0 Cp T := by
  have hC : ContinuousOn Ce (Set.Icc 0 T) := hcont.mono Set.Icc_subset_Ici_self
  have hu : ∀ s ∈ Set.Ioo 0 T \ S, HasDerivAt (fun y => exp (ke0 * y) * Ce y)
      (exp (ke0 * s) * (ke0 * Cp s)) s := by
    intro s hs
    have he : HasDerivAt (fun y => exp (ke0 * y)) (exp (ke0 * s) * ke0) s := by
      simpa using ((hasDerivAt_id s).const_mul ke0).exp
    exact (he.mul (hode s hs.1.1 hs.2)).congr_deriv (by ring)
  have hcu : ContinuousOn (fun y => exp (ke0 * y) * Ce y) (Set.Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul hC
  have hiu : IntervalIntegrable (fun s => exp (ke0 * s) * (ke0 * Cp s)) volume 0 T :=
    ((hCp T hT).const_mul ke0).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le _ _ hT hS hcu hu hiu
  rw [h0, mul_zero, sub_zero] at hftc
  have hfactor : ∫ s in 0..T, exp (-ke0 * (T - s)) * (ke0 * Cp s) =
      exp (-ke0 * T) * ∫ s in 0..T, exp (ke0 * s) * (ke0 * Cp s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : exp (-ke0 * (T - s)) = exp (-ke0 * T) * exp (ke0 * s) := by
      rw [← exp_add]
      ring_nf
    rw [hexp]
    ring
  unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
  rw [zero_mul, zero_add, hfactor, hftc, ← mul_assoc, ← exp_add]
  simp

/-- **Nonnegative effect.** For `ke0 > 0`, nonnegative plasma input on `[0, t]`, and `Ce0 ≥ 0`, the
effect at `t ≥ 0` is nonnegative. No integrability of `Cp` is assumed: where the integrand is not
integrable the integral is `0`, and the effect is `Ce0 * exp (-ke0 * t) ≥ 0`. -/
theorem effectConc_nonneg {ke0 Ce0 t : ℝ} {Cp : ℝ → ℝ} (hke : 0 < ke0)
    (hCe : 0 ≤ Ce0) (ht : 0 ≤ t) (hCp : ∀ s ∈ Set.Icc 0 t, 0 ≤ Cp s) :
    0 ≤ effectConc ke0 Ce0 Cp t := by
  unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
  apply add_nonneg
  · exact mul_nonneg hCe (Real.exp_nonneg _)
  · apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hke.le (hCp s hs))

/-- **Zero input and zero initial effect give zero effect.** -/
theorem effectConc_zero_input (ke0 t : ℝ) :
    effectConc ke0 0 (fun _ => 0) t = 0 := by
  unfold effectConc MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
  simp

end MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment
