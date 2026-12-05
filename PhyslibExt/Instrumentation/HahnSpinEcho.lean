/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hahn spin echo

## i. Overview

For ideal pulses and static detunings, the conjugation at the second pulse reverses the
accumulated phase. The subsequent free precession undoes it at twice the pulse delay.
The echo shape here is for the undamped model; the damped peak assumes a prescribed,
common exponential attenuation. No diffusion or time-varying detuning is modeled.

## ii. Key result

- `WantedExt.Physics.hahn_spin_echo`: pointwise and ensemble refocusing, symmetry of the
  undamped signal modulus, and the peak under the prescribed attenuation.

## iii. References

- MIT Department of Physics, *Pulsed Nuclear Magnetic Resonance: Spin Echoes*, MIT OpenCourseWare
  8.13–8.14 Junior Lab guide, Fall 2016–Spring 2017, §II.5 and Fig. 2: the idealized two-pulse
  sequence and refocusing at `2 * τ`.
- E. L. Hahn, *Spin Echoes*, Phys. Rev. 80 (1950), 580–594, DOI `10.1103/PhysRev.80.580`:
  the original report of spin echoes.
-/

open MeasureTheory Complex

namespace WantedExt.Physics

/-- Work in the frame rotating at the reference frequency, for an ensemble of spins with static
detunings `δ : ℝ` distributed according to a probability measure `μ`, with relaxation neglected.
After an ideal instantaneous `π / 2` pulse at time `0`, the transverse magnetization of the spin of
detuning `δ`, written as the complex number `m δ t`, is `exp (i * δ * t)` for `0 ≤ t < τ`, where
`τ > 0`. An ideal instantaneous `π` pulse about the in-plane axis at time `τ` maps the transverse
value just before it, `exp (i * δ * τ)`, to its complex conjugate, so that `m δ τ` is that
conjugate; after it free precession resumes: `m δ t = m δ τ * exp (i * δ * (t - τ))` for `t ≥ τ`.
The normalized signal is the ensemble average `S t = ∫ δ, m δ t ∂μ`. Then:

1. for `t ≥ τ`, `m δ t = exp (i * δ * (t - 2 * τ))` for every `δ`; in particular `m δ (2 * τ) = 1`;
2. `S (2 * τ) = 1` for every probability measure `μ`, while the free-induction signal before the
   pulse is `S t = ∫ δ, exp (i * δ * t) ∂μ` for `0 ≤ t < τ`;
3. for `t ≥ τ`, `S t = ∫ δ, exp (i * δ * (t - 2 * τ)) ∂μ`, and for `0 ≤ s ≤ τ`,
   `‖S (2 * τ + s)‖ = ‖S (2 * τ - s)‖ = ‖∫ δ, exp (i * δ * s) ∂μ‖`: the echo is symmetric about
   `2 * τ` and has the shape of the free-induction decay;
4. if each spin's transverse amplitude also decays by the factor `exp (-t / T₂)`, with `T₂ > 0`, the
   signal at `2 * τ` has modulus `exp (-(2 * τ) / T₂)`.

Static means each detuning is constant in time; diffusion through field gradients and fluctuating
fields are outside this statement.

Sources: MIT Department of Physics, *Pulsed Nuclear Magnetic Resonance: Spin Echoes* (Junior Lab
guide, 8.13–8.14), Section II.5; E. L. Hahn, *Spin echoes*, Physical Review 80 (1950), 580–594. -/
public theorem hahn_spin_echo {τ T₂ : ℝ} (hτ : 0 < τ) (hT₂ : 0 < T₂)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ → ℝ → ℂ)
    (hFree : ∀ δ t : ℝ, 0 ≤ t → t < τ → m δ t = exp (↑(δ * t) * I))
    (hPulse : ∀ δ : ℝ, m δ τ = (starRingEnd ℂ) (exp (↑(δ * τ) * I)))
    (hResume : ∀ δ t : ℝ, τ ≤ t → m δ t = m δ τ * exp (↑(δ * (t - τ)) * I)) :
    let S : ℝ → ℂ := fun t => ∫ δ, m δ t ∂μ
    (∀ δ t : ℝ, τ ≤ t → m δ t = exp (↑(δ * (t - 2 * τ)) * I)) ∧ (∀ δ : ℝ, m δ (2 * τ) = 1) ∧
    (S (2 * τ) = 1 ∧ ∀ t : ℝ, 0 ≤ t → t < τ → S t = ∫ δ, exp (↑(δ * t) * I) ∂μ) ∧
    (∀ t : ℝ, τ ≤ t → S t = ∫ δ, exp (↑(δ * (t - 2 * τ)) * I) ∂μ) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ τ →
      ‖S (2 * τ + s)‖ = ‖S (2 * τ - s)‖ ∧ ‖S (2 * τ + s)‖ = ‖∫ δ, exp (↑(δ * s) * I) ∂μ‖) ∧
    ‖∫ δ, (↑(Real.exp (-(2 * τ) / T₂)) : ℂ) * m δ (2 * τ) ∂μ‖ = Real.exp (-(2 * τ) / T₂) := by
  dsimp only
  have hconj (a : ℝ) : (starRingEnd ℂ) (exp (↑a * I)) = exp (↑(-a) * I) := by
    rw [← Complex.exp_conj]
    simp
  have hpost (δ t : ℝ) (ht : τ ≤ t) : m δ t = exp (↑(δ * (t - 2 * τ)) * I) := by
    rw [hResume δ t ht, hPulse δ, hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpeak (δ : ℝ) : m δ (2 * τ) = 1 := by
    rw [hpost δ (2 * τ) (by linarith)]
    simp
  have hsignal (t : ℝ) (ht : τ ≤ t) :
      (∫ δ, m δ t ∂μ) = ∫ δ, exp (↑(δ * (t - 2 * τ)) * I) ∂μ := by
    simp_rw [hpost _ t ht]
  refine ⟨hpost, hpeak, ⟨?_, ?_⟩, hsignal, ?_, ?_⟩
  · simp [hpeak]
  · intro t ht hlt
    simp_rw [hFree _ t ht hlt]
  · intro s hs hle
    -- Both times are post-pulse, including the left-hand time when `s = τ`.
    have hplus := hsignal (2 * τ + s) (by linarith)
    have hminus := hsignal (2 * τ - s) (by linarith)
    rw [show 2 * τ + s - 2 * τ = s by ring] at hplus
    rw [show 2 * τ - s - 2 * τ = -s by ring] at hminus
    refine ⟨?_, congrArg norm hplus⟩
    rw [hplus, hminus]
    simp_rw [mul_neg, ← hconj]
    rw [integral_conj, Complex.norm_conj]
  · have hdecay : Real.exp (-(2 * τ) / T₂) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hT₂)⟩
    have hnorm : ‖(↑(Real.exp (-(2 * τ) / T₂)) : ℂ)‖ = Real.exp (-(2 * τ) / T₂) :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg hdecay.1.le)
    simpa [hpeak] using hnorm

end WantedExt.Physics
