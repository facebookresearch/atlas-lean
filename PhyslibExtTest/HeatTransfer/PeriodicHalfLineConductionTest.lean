/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.HeatTransfer.PeriodicHalfLineConduction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic heat conduction on a half-line: fixtures

Checks for `PhyslibExt.HeatTransfer.PeriodicHalfLineConduction`.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

- The attenuated and delayed wave $A_0 e^{-\beta x} \cos(\omega t - \beta x)$ with
  $\beta = \sqrt{\omega / (2k)}$ is a bounded steady periodic response.
- The growing wave $A_0 e^{\beta x} \cos(\omega t + \beta x)$ solves the heat equation and has the
  right surface temperature, but its complex depth amplitude is unbounded, so it is not one.
- For a nonzero amplitude the zero field is not one; for the amplitude $0$ it is.
-/

namespace PhyslibExtTest.HeatTransfer.PeriodicHalfLineConductionTest

open PhyslibExt.HeatTransfer.PeriodicHalfLineConduction
open MetaMathlibExt (partialDeriv)
open PhyslibExt.Circuits.RMSAveragePower (peakWaveform)
open PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions (angularFrequency)

/-- The value at $(x, t)$ of the field
$e^{-\beta x} (a \cos(\omega t - \beta x) + b \sin(\omega t - \beta x))$. -/
noncomputable def mode (β ω a b : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.exp (-β * p 0) * (a * Real.cos (ω * p 1 - β * p 0) + b * Real.sin (ω * p 1 - β * p 0))

lemma contDiff_mode (β ω a b : ℝ) : ContDiff ℝ 2 (mode β ω a b) := by
  unfold mode
  fun_prop

lemma partialDeriv_mode_zero (β ω a b : ℝ) :
    partialDeriv (mode β ω a b) 0 = mode β ω (-β * (a + b)) (β * (a - b)) := by
  funext p
  set θ : ℝ := ω * p 1 - β * p 0
  have hslice : (fun s : ℝ => mode β ω a b (p + s • Pi.single 0 (1 : ℝ))) =
      fun s => Real.exp (-β * (p 0 + s)) *
        (a * Real.cos (θ - β * s) + b * Real.sin (θ - β * s)) := by
    funext s
    simp only [mode, Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
    simp
    ring_nf
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-β * (p 0 + s)))
      (Real.exp (-β * (p 0 + 0)) * (-β * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_mul (-β)).exp
  have hA : HasDerivAt (fun s : ℝ => θ - β * s) (-(β * 1)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_sub θ
  have hC := (hA.cos.const_mul a).add (hA.sin.const_mul b)
  have hD : HasDerivAt (fun s : ℝ => Real.exp (-β * (p 0 + s)) *
      (a * Real.cos (θ - β * s) + b * Real.sin (θ - β * s))) _ 0 := hE.mul hC
  show deriv (fun s : ℝ => mode β ω a b (p + s • Pi.single 0 (1 : ℝ))) 0 = _
  rw [hslice, hD.deriv]
  simp only [mode, θ, add_zero, mul_zero, sub_zero, mul_one]
  ring

lemma partialDeriv_mode_one (β ω a b : ℝ) :
    partialDeriv (mode β ω a b) 1 = mode β ω (b * ω) (-(a * ω)) := by
  funext p
  set θ : ℝ := ω * p 1 - β * p 0
  have hslice : (fun s : ℝ => mode β ω a b (p + s • Pi.single 1 (1 : ℝ))) =
      fun s => Real.exp (-β * p 0) *
        (a * Real.cos (θ + ω * s) + b * Real.sin (θ + ω * s)) := by
    funext s
    simp only [mode, Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
    simp
    ring_nf
  have hA : HasDerivAt (fun s : ℝ => θ + ω * s) (ω * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul ω).const_add θ
  have hC : HasDerivAt (fun s : ℝ => Real.exp (-β * p 0) *
      (a * Real.cos (θ + ω * s) + b * Real.sin (θ + ω * s))) _ 0 :=
    ((hA.cos.const_mul a).add (hA.sin.const_mul b)).const_mul (Real.exp (-β * p 0))
  show deriv (fun s : ℝ => mode β ω a b (p + s • Pi.single 1 (1 : ℝ))) 0 = _
  rw [hslice, hC.deriv]
  simp only [mode, θ, add_zero, mul_zero, mul_one]
  ring

lemma heat_mode {k β ω A₀ : ℝ} (h : 2 * k * (β * β) = ω) (p : Fin 2 → ℝ) :
    partialDeriv (mode β ω A₀ 0) 1 p = k * partialDeriv (partialDeriv (mode β ω A₀ 0) 0) 0 p := by
  rw [partialDeriv_mode_one, partialDeriv_mode_zero, partialDeriv_mode_zero]
  simp only [mode]
  linear_combination (Real.exp (-β * p 0) * A₀ * Real.sin (ω * p 1 - β * p 0)) * h

/-- The attenuated and delayed wave $A_0 e^{-\beta x} \cos(\omega t - \beta x)$, with
$\omega = 2\pi\nu$ and $\beta = \sqrt{\omega / (2k)}$, is a bounded steady periodic response. -/
example {k ν A₀ : ℝ} (hk : 0 < k) (hν : 0 < ν) :
    IsBoundedSteadyPeriodicResponse k ν A₀
      (mode (Real.sqrt (angularFrequency ν / (2 * k))) (angularFrequency ν) A₀ 0) := by
  set ω := angularFrequency ν with hω
  set β := Real.sqrt (ω / (2 * k)) with hβ
  have hωpos : 0 < ω := by
    rw [hω, angularFrequency]
    positivity
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hββ : 2 * k * (β * β) = ω := by
    rw [hβ, Real.mul_self_sqrt (by positivity)]
    field_simp
  refine ⟨(contDiff_mode β ω A₀ 0).contDiffOn,
    (contDiff_mode β ω A₀ 0).continuous.continuousOn, ?_, ?_, ?_⟩
  · exact fun p _ => heat_mode hββ p
  · intro t
    simp [mode, hω]
  · refine ⟨fun x => (A₀ : ℂ) * Complex.exp (-(1 + Complex.I) * β * x), by simp, ⟨|A₀|, ?_⟩, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-(1 + Complex.I) * (β : ℂ) * (x : ℂ)).re = -(β * x) := by simp
      rw [hre]
      have : Real.exp (-(β * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith [abs_nonneg A₀]
    · intro x _ t
      have hz : (A₀ : ℂ) * Complex.exp (-(1 + Complex.I) * β * x) *
          Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) =
          (A₀ : ℂ) * Complex.exp (-(1 + Complex.I) * β * x + ((ω * t : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_add]
        ring
      simp only [peakWaveform]
      rw [hz, Complex.re_ofReal_mul, Complex.exp_re]
      simp only [mode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero]
      have hre : (-(1 + Complex.I) * (β : ℂ) * (x : ℂ) +
          ((ω * t : ℝ) : ℂ) * Complex.I).re = -β * x := by simp
      have him : (-(1 + Complex.I) * (β : ℂ) * (x : ℂ) +
          ((ω * t : ℝ) : ℂ) * Complex.I).im = ω * t - β * x := by simp; ring
      rw [hre, him]
      ring

/-- The growing wave $A_0 e^{\beta x} \cos(\omega t + \beta x)$ solves the heat equation and has
the surface temperature $A_0 \cos(\omega t)$, yet it fails the definition: its complex depth
amplitude has modulus $A_0 e^{\beta x}$, which is unbounded. -/
example {k ν A₀ : ℝ} (hk : 0 < k) (hν : 0 < ν) (hA : 0 < A₀) :
    (∀ p : Fin 2 → ℝ,
      partialDeriv
          (mode (-Real.sqrt (angularFrequency ν / (2 * k))) (angularFrequency ν) A₀ 0) 1 p =
        k * partialDeriv (partialDeriv
          (mode (-Real.sqrt (angularFrequency ν / (2 * k))) (angularFrequency ν) A₀ 0) 0) 0 p) ∧
    (∀ t : ℝ, mode (-Real.sqrt (angularFrequency ν / (2 * k))) (angularFrequency ν) A₀ 0 ![0, t] =
      A₀ * Real.cos (angularFrequency ν * t)) ∧
    ¬ IsBoundedSteadyPeriodicResponse k ν A₀
      (mode (-Real.sqrt (angularFrequency ν / (2 * k))) (angularFrequency ν) A₀ 0) := by
  set ω := angularFrequency ν with hω
  set β := Real.sqrt (ω / (2 * k)) with hβ
  have hωpos : 0 < ω := by
    rw [hω, angularFrequency]
    positivity
  have hβpos : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hββ : 2 * k * (-β * -β) = ω := by
    rw [neg_mul_neg, hβ, Real.mul_self_sqrt (by positivity)]
    field_simp
  refine ⟨fun p => heat_mode hββ p, fun t => by simp [mode], ?_⟩
  rintro ⟨-, -, -, -, X, -, ⟨C, hC⟩, hform⟩
  have hnorm : ∀ x : ℝ, 0 ≤ x → ‖X x‖ = A₀ * Real.exp (β * x) := by
    intro x hx
    have h0 := hform x hx 0
    have h1 := hform x hx (Real.pi / 2 / ω)
    have hq : ω * (Real.pi / 2 / ω) = Real.pi / 2 := by field_simp
    simp only [peakWaveform, mode, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, neg_neg] at h0 h1
    rw [hq, Complex.exp_mul_I] at h1
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul,
      Complex.mul_I_re] at h1
    rw [Real.cos_pi_div_two_sub, neg_mul, Real.sin_neg] at h1
    have hre : (X x).re = A₀ * Real.exp (β * x) * Real.cos (β * x) := by
      rw [← h0, zero_sub, neg_mul, neg_neg]
      ring
    have him : (X x).im = A₀ * Real.exp (β * x) * Real.sin (β * x) := by
      linarith
    have hsq : ‖X x‖ ^ 2 = (A₀ * Real.exp (β * x)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      linear_combination (A₀ * Real.exp (β * x)) ^ 2 * Real.cos_sq_add_sin_sq (β * x)
    have hpos : 0 ≤ A₀ * Real.exp (β * x) := by positivity
    nlinarith [norm_nonneg (X x), sq_nonneg (‖X x‖ - A₀ * Real.exp (β * x)),
      sq_nonneg (‖X x‖ + A₀ * Real.exp (β * x))]
  have hgrow : Filter.Tendsto (fun x : ℝ => A₀ * Real.exp (β * x)) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hβpos)).const_mul_atTop hA
  obtain ⟨x, hxC, hx0, hxbig⟩ :=
    (hC.and ((Filter.eventually_ge_atTop (0 : ℝ)).and (hgrow.eventually_gt_atTop C))).exists
  rw [hnorm x hx0] at hxC
  linarith

/-- For a nonzero amplitude the zero field is not a response: its surface temperature is not
$A_0 \cos(\omega t)$. -/
example (k ν A₀ : ℝ) (hA : A₀ ≠ 0) : ¬ IsBoundedSteadyPeriodicResponse k ν A₀ fun _ => 0 := by
  rintro ⟨-, -, -, hsurf, -⟩
  have h := hsurf 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  exact hA h.symm

/-- For the amplitude $A_0 = 0$ the zero field is a response, whatever $k$ and $\nu$. -/
example (k ν : ℝ) : IsBoundedSteadyPeriodicResponse k ν 0 fun _ => 0 := by
  refine ⟨contDiffOn_const, continuousOn_const, fun p _ => by simp [partialDeriv],
    fun t => by simp, fun _ => 0, rfl, ⟨0, by simp⟩, fun x _ t => by simp [peakWaveform]⟩

end PhyslibExtTest.HeatTransfer.PeriodicHalfLineConductionTest
