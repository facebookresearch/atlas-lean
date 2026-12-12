/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Phase equations of the two-amplitude Josephson junction model

## 1. Amplitude and phase dynamics

The two coupled amplitude equations are taken as hypotheses; the argument does not model the
external circuit. The potentials are not restricted to the antisymmetric bias convention.
-/

open Set Complex

namespace WantedExt.Physics

private lemma derivWithin_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) : derivWithin f {t} t = 0 := by
  apply derivWithin_zero_of_not_accPt
  rw [AccPt, nhdsWithin, inf_assoc, Filter.inf_principal, compl_inter_self]
  simp

private lemma polar_derivWithin {s : Set ℝ} {t : ℝ} {ρ θ : ℝ → ℝ}
    (hρ : DifferentiableWithinAt ℝ ρ s t) (hθ : DifferentiableWithinAt ℝ θ s t)
    (hpos : 0 < ρ t) :
    derivWithin (fun u => ↑(Real.sqrt (ρ u)) * exp (↑(θ u) * Complex.I)) s t =
      (↑(derivWithin ρ s t / (2 * Real.sqrt (ρ t))) +
        ↑(Real.sqrt (ρ t) * derivWithin θ s t) * Complex.I) * exp (↑(θ t) * Complex.I) := by
  by_cases h : UniqueDiffWithinAt ℝ s t
  · have hsqrt : HasDerivWithinAt (fun u => (↑(Real.sqrt (ρ u)) : ℂ))
        (↑(derivWithin ρ s t / (2 * Real.sqrt (ρ t)))) s t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
          (hρ.hasDerivWithinAt.sqrt hpos.ne')
    have hphase : HasDerivWithinAt (fun u => (↑(θ u) : ℂ)) (↑(derivWithin θ s t)) s t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hθ.hasDerivWithinAt
    change derivWithin ((fun u => (↑(Real.sqrt (ρ u)) : ℂ)) *
      (fun u => exp (↑(θ u) * Complex.I))) s t = _
    rw [(hsqrt.mul (hphase.mul_const Complex.I).cexp).derivWithin h, Complex.ofReal_mul]
    ring
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt h]

private lemma channel_equation_iff {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hs : 0 < s)
    (U K θ φ dr dθ : ℝ) :
    Complex.I * ↑ħ * ((↑(dr / (2 * Real.sqrt r)) + ↑(Real.sqrt r * dθ) * Complex.I) *
        exp (↑θ * Complex.I)) =
      ↑U * (↑(Real.sqrt r) * exp (↑θ * Complex.I)) +
        ↑K * (↑(Real.sqrt s) * exp (↑φ * Complex.I)) ↔
    dr = 2 * K / ħ * Real.sqrt (r * s) * Real.sin (φ - θ) ∧
      dθ = -U / ħ - K / ħ * Real.sqrt (s / r) * Real.cos (φ - θ) := by
  have hrotate : exp (↑φ * Complex.I) = exp (↑(φ - θ) * Complex.I) * exp (↑θ * Complex.I) := by
    rw [← exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have hfactor :
      ↑U * (↑(Real.sqrt r) * exp (↑θ * Complex.I)) +
        ↑K * (↑(Real.sqrt s) * exp (↑φ * Complex.I)) =
      (↑U * ↑(Real.sqrt r) + ↑K * ↑(Real.sqrt s) * exp (↑(φ - θ) * Complex.I)) *
        exp (↑θ * Complex.I) := by
    rw [hrotate]
    ring
  -- Cancel the common phase before comparing coordinates.
  rw [hfactor, ← mul_assoc, mul_left_inj' (exp_ne_zero _), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff,
    Real.sqrt_mul hr.le, Real.sqrt_div hs.le]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one,
    one_mul, sub_zero, zero_sub, add_im, mul_im, add_zero, zero_add]
  have hroot := (Real.sqrt_pos.2 hr).ne'
  constructor
  · rintro ⟨hre, him⟩
    constructor
    · field_simp [hħ.ne']
      field_simp [hroot] at him
      linear_combination him
    · field_simp [hħ.ne', hroot]
      linear_combination -hre
  · rintro ⟨hdr, hdθ⟩
    rw [hdr, hdθ]
    constructor <;> field_simp [hħ.ne', hroot]
    ring

/-- Let `ħ > 0`, `K : ℝ`, let `I` be an interval of `ℝ`, and let
`U₁, U₂ : ℝ → ℝ` be continuous on `I`. Let `ρ₁, ρ₂` be positive on `I` and `θ₁, θ₂` be real,
all continuously differentiable on `I` (derivatives within `I`), and put
`ψⱼ t = √(ρⱼ t) * exp (i * θⱼ t)` and `δ t = θ₂ t - θ₁ t`. Then, on `I`,
`i ħ ψ₁' = U₁ ψ₁ + K ψ₂` and `i ħ ψ₂' = U₂ ψ₂ + K ψ₁` hold if and only if, on `I`,
`ρ₁' = (2 K / ħ) √(ρ₁ ρ₂) sin δ`, `ρ₂' = -(2 K / ħ) √(ρ₁ ρ₂) sin δ`,
`θ₁' = -U₁ / ħ - (K / ħ) √(ρ₂ / ρ₁) cos δ` and
`θ₂' = -U₂ / ħ - (K / ħ) √(ρ₁ / ρ₂) cos δ`. In that case `ρ₁ + ρ₂` is constant on `I`, and
`δ' = (U₁ - U₂) / ħ + (K / ħ) (√(ρ₂ / ρ₁) - √(ρ₁ / ρ₂)) cos δ`, so `δ' = (U₁ - U₂) / ħ` wherever
`ρ₁ = ρ₂`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Section 21-9: the coupled amplitude equations with general `U₁, U₂`, which
precede Eq. (21.40), and Eqs. (21.42) and (21.43), which print them with `U₁ = -U₂`. -/
public theorem josephson_phase_equations {ħ K : ℝ} (hħ : 0 < ħ) (I : Set ℝ)
    (hI : I.OrdConnected) (U₁ U₂ : ℝ → ℝ)
    (hU₁ : ContinuousOn U₁ I) (hU₂ : ContinuousOn U₂ I) (ρ₁ ρ₂ θ₁ θ₂ : ℝ → ℝ)
    (hρ₁ : ContDiffOn ℝ 1 ρ₁ I) (hρ₂ : ContDiffOn ℝ 1 ρ₂ I) (hθ₁ : ContDiffOn ℝ 1 θ₁ I)
    (hθ₂ : ContDiffOn ℝ 1 θ₂ I) (hpos₁ : ∀ t ∈ I, 0 < ρ₁ t) (hpos₂ : ∀ t ∈ I, 0 < ρ₂ t) :
    let ψ₁ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₁ t)) * exp (↑(θ₁ t) * Complex.I)
    let ψ₂ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₂ t)) * exp (↑(θ₂ t) * Complex.I)
    let δ : ℝ → ℝ := fun t => θ₂ t - θ₁ t
    ((∀ t ∈ I, Complex.I * ↑ħ * derivWithin ψ₁ I t = ↑(U₁ t) * ψ₁ t + ↑K * ψ₂ t ∧
        Complex.I * ↑ħ * derivWithin ψ₂ I t = ↑(U₂ t) * ψ₂ t + ↑K * ψ₁ t) ↔
      ∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) ∧
    ((∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) →
      (∃ c : ℝ, ∀ t ∈ I, ρ₁ t + ρ₂ t = c) ∧
      ∀ t ∈ I, derivWithin δ I t = (U₁ t - U₂ t) / ħ +
          K / ħ * (Real.sqrt (ρ₂ t / ρ₁ t) - Real.sqrt (ρ₁ t / ρ₂ t)) * Real.cos (δ t) ∧
        (ρ₁ t = ρ₂ t → derivWithin δ I t = (U₁ t - U₂ t) / ħ)) := by
  -- The potentials occur pointwise; their continuity is retained in the statement.
  have _ := hU₁
  have _ := hU₂
  let ψ (ρ θ : ℝ → ℝ) (t : ℝ) : ℂ := ↑(Real.sqrt (ρ t)) * exp (↑(θ t) * Complex.I)
  have channel {ρ σ θ φ : ℝ → ℝ} (U : ℝ → ℝ) {t : ℝ} (ht : t ∈ I)
      (hρ : ContDiffOn ℝ 1 ρ I) (hθ : ContDiffOn ℝ 1 θ I)
      (hp : 0 < ρ t) (hq : 0 < σ t) :
      Complex.I * ↑ħ * derivWithin (ψ ρ θ) I t = ↑(U t) * ψ ρ θ t + ↑K * ψ σ φ t ↔
      derivWithin ρ I t = 2 * K / ħ * Real.sqrt (ρ t * σ t) * Real.sin (φ t - θ t) ∧
        derivWithin θ I t = -U t / ħ - K / ħ * Real.sqrt (σ t / ρ t) * Real.cos (φ t - θ t) := by
    dsimp only [ψ]
    by_cases hsingle : I = {t}
    · subst I
      simp only [derivWithin_singleton] at ⊢
      simpa using channel_equation_iff hħ hp hq (U t) K (θ t) (φ t) 0 0
    · rw [polar_derivWithin (hρ.differentiableOn_one t ht) (hθ.differentiableOn_one t ht) hp]
      exact channel_equation_iff hħ hp hq (U t) K (θ t) (φ t) _ _
  dsimp only
  constructor
  · have first {t : ℝ} (ht : t ∈ I) :=
      channel (φ := θ₂) U₁ ht hρ₁ hθ₁ (hpos₁ t ht) (hpos₂ t ht)
    have second {t : ℝ} (ht : t ∈ I) :=
      channel (φ := θ₁) U₂ ht hρ₂ hθ₂ (hpos₂ t ht) (hpos₁ t ht)
    have hswap (t : ℝ) : θ₁ t - θ₂ t = -(θ₂ t - θ₁ t) := by ring
    simp only [hswap, Real.sin_neg, Real.cos_neg, mul_neg, mul_comm (ρ₂ _) (ρ₁ _)] at second
    constructor
    · intro hamp t ht
      obtain ⟨h₁, h₂⟩ := hamp t ht
      obtain ⟨hd₁, hp₁⟩ := (first ht).1 h₁
      obtain ⟨hd₂, hp₂⟩ := (second ht).1 h₂
      exact ⟨hd₁, hd₂, hp₁, hp₂⟩
    · intro hphase t ht
      obtain ⟨hd₁, hd₂, hp₁, hp₂⟩ := hphase t ht
      exact ⟨(first ht).2 ⟨hd₁, hp₁⟩, (second ht).2 ⟨hd₂, hp₂⟩⟩
  · intro hphase
    constructor
    · by_cases hne : I.Nonempty
      · obtain ⟨t₀, ht₀⟩ := hne
        refine ⟨ρ₁ t₀ + ρ₂ t₀, fun t ht => ?_⟩
        refine (convex_iff_ordConnected.mpr hI).is_const_of_fderivWithin_eq_zero
          (hρ₁.differentiableOn_one.add hρ₂.differentiableOn_one) ?_ ht ht₀
        intro u hu
        rw [← toSpanSingleton_derivWithin, derivWithin_add
          (hρ₁.differentiableOn_one u hu) (hρ₂.differentiableOn_one u hu),
          (hphase u hu).1, (hphase u hu).2.1, add_neg_cancel]
        ext
        simp
      · exact ⟨0, fun t ht => (hne ⟨t, ht⟩).elim⟩
    · intro t ht
      have hδ : derivWithin (fun u => θ₂ u - θ₁ u) I t =
          (U₁ t - U₂ t) / ħ + K / ħ *
            (Real.sqrt (ρ₂ t / ρ₁ t) - Real.sqrt (ρ₁ t / ρ₂ t)) * Real.cos (θ₂ t - θ₁ t) := by
        change derivWithin (θ₂ - θ₁) I t = _
        rw [derivWithin_sub (hθ₂.differentiableOn_one t ht) (hθ₁.differentiableOn_one t ht),
          (hphase t ht).2.2.1, (hphase t ht).2.2.2, sub_div]
        ring
      exact ⟨hδ, fun heq => by simpa only [heq, sub_self, mul_zero, zero_mul, add_zero] using hδ⟩

end WantedExt.Physics
