/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fringe visibility of two partially coherent beams

For complex amplitudes with finite second moments and strictly positive mean intensities on a
probability space, this module proves the intensity formulas, the coherence bound and its
almost-everywhere equality case, attained extrema, and the visibility bounds. The proof uses
complex L², the polar representation of complex numbers, and positive-real arithmetic.

Sources: F. Zernike, *The concept of degree of coherence and its application to optical problems*,
Physica 5 (1938), 785–795; R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on
Physics*, Volume I, New Millennium Edition, Sections 32-4 and 29-5.
-/

open MeasureTheory Complex

namespace MathlibExt.Physics

private theorem intensity_norm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ℂ) (h : MemLp E 2 P) :
    (∫ ω, ‖E ω‖ ^ 2 ∂P) = ‖h.toLp E‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with ω hω
  simp [hω, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
private theorem mutual_inner {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E₁ E₂ : Ω → ℂ) (h₁ : MemLp E₁ 2 P) (h₂ : MemLp E₂ 2 P) :
    (∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P) = inner ℂ (h₂.toLp E₂) (h₁.toLp E₁) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with ω hω₁ hω₂
  simp [hω₁, hω₂, RCLike.inner_apply]
private theorem intensity_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E₁ E₂ : Ω → ℂ) (h₁ : MemLp E₁ 2 P) (h₂ : MemLp E₂ 2 P) (φ : ℝ) :
    (∫ ω, ‖E₁ ω + exp (↑φ * I) * E₂ ω‖ ^ 2 ∂P) =
      (∫ ω, ‖E₁ ω‖ ^ 2 ∂P) + (∫ ω, ‖E₂ ω‖ ^ 2 ∂P) +
        2 * (exp (-(↑φ * I)) * ∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P).re := by
  have h := h₁.add (h₂.const_smul (exp (↑φ * I)))
  change (∫ ω, ‖(E₁ + exp (↑φ * I) • E₂) ω‖ ^ 2 ∂P) = _
  rw [intensity_norm P _ h, h₁.toLp_add (h₂.const_smul (exp (↑φ * I))),
    MemLp.toLp_const_smul (exp (↑φ * I)) h₂,
    norm_add_sq (𝕜 := ℂ), norm_smul, norm_exp_ofReal_mul_I, one_mul,
    ← intensity_norm P E₁ h₁, ← intensity_norm P E₂ h₂, inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) (h₁.toLp E₁) (h₂.toLp E₂), ← mutual_inner P E₁ E₂ h₁ h₂]
  have hexp : (starRingEnd ℂ) (exp (↑φ * I)) = exp (-(↑φ * I)) := by
    simp [← exp_conj]
  have hre := congrArg Complex.re (map_mul (starRingEnd ℂ)
    (exp (↑φ * I)) (starRingEnd ℂ (∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P)))
  simp only [hexp, starRingEnd_self_apply, conj_re] at hre
  change _ + 2 * (exp (↑φ * I) * (starRingEnd ℂ)
    (∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P)).re + _ = _
  rw [hre]
  ring
private theorem phase_re (z : ℂ) (φ : ℝ) :
    (exp (-(↑φ * I)) * z).re = ‖z‖ * Real.cos (φ - arg z) := by
  rw [Real.cos_sub]
  simp only [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, add_zero, mul_one, neg_zero, Real.exp_zero,
    Real.cos_neg, Real.sin_neg, one_mul]
  rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z]
  ring


/-- Let `E₁` and `E₂` be complex random variables with finite second moments on a probability space
`(Ω, P)`, standing for the two beam amplitudes at one point; the expectation `𝔼` is the ensemble
average with respect to `P`. Reading it as a time average along one realization needs an ergodicity
assumption, which the statement does not make. Put `I₁ = 𝔼 ‖E₁‖ ^ 2 > 0` and `I₂ = 𝔼 ‖E₂‖ ^ 2 > 0`,
the mutual coherence `Γ = 𝔼 (E₁ * conj E₂)` and `γ = Γ / √(I₁ * I₂)`. For a relative phase `φ : ℝ`
let `J φ = 𝔼 ‖E₁ + exp (i * φ) * E₂‖ ^ 2`, and let the fringe visibility be
`V = (max_φ J φ - min_φ J φ) / (max_φ J φ + min_φ J φ)`. Then:

1. `J φ = I₁ + I₂ + 2 * Re (exp (-(i * φ)) * Γ) =
   I₁ + I₂ + 2 * √(I₁ * I₂) * ‖γ‖ * cos (φ - arg γ)` for every `φ`;
2. `‖γ‖ ≤ 1`, with equality if and only if `E₂ = c * E₁` almost surely for a constant `c`;
   `γ = 0` exactly when `Γ = 0` (uncorrelated in the uncentred optical sense), and then
   `J φ = I₁ + I₂` for every `φ`; with the means `m₁ = 𝔼 E₁` and `m₂ = 𝔼 E₂`, if the centred
   covariance `Γ - m₁ * conj m₂` is zero, then `γ = 0` if and only if `m₁ = 0` or `m₂ = 0`;
3. `max_φ J φ = I₁ + I₂ + 2 * √(I₁ * I₂) * ‖γ‖` and `min_φ J φ = I₁ + I₂ - 2 * √(I₁ * I₂) * ‖γ‖`
   are attained, so `V = 2 * √(I₁ * I₂) * ‖γ‖ / (I₁ + I₂)`;
4. `V ≤ ‖γ‖`, with equality if and only if `I₁ = I₂` or `γ = 0`, and `V ≤ 2 * √r / (1 + r)` with
   `r = I₂ / I₁`, with equality when `‖γ‖ = 1`; for `‖γ‖ = 1` and `I₁ ≠ I₂` this gives `V < 1`.

In a two-slit pattern `φ` varies with position through the path difference; treating `γ` as constant
across the observed fringes assumes path differences much shorter than the coherence length.

Sources: F. Zernike, *The concept of degree of coherence and its application to optical problems*,
Physica 5 (1938), 785–795; R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on
Physics*, Volume I, New Millennium Edition, Sections 32-4 and 29-5. -/
public theorem fringe_visibility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E₁ E₂ : Ω → ℂ) (h₁ : MemLp E₁ 2 P) (h₂ : MemLp E₂ 2 P)
    (hI₁ : 0 < ∫ ω, ‖E₁ ω‖ ^ 2 ∂P) (hI₂ : 0 < ∫ ω, ‖E₂ ω‖ ^ 2 ∂P) :
    let I₁ : ℝ := ∫ ω, ‖E₁ ω‖ ^ 2 ∂P
    let I₂ : ℝ := ∫ ω, ‖E₂ ω‖ ^ 2 ∂P
    let Γ : ℂ := ∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P
    let γ : ℂ := Γ / ↑(Real.sqrt (I₁ * I₂))
    let m₁ : ℂ := ∫ ω, E₁ ω ∂P
    let m₂ : ℂ := ∫ ω, E₂ ω ∂P
    let J : ℝ → ℝ := fun φ => ∫ ω, ‖E₁ ω + exp (↑φ * I) * E₂ ω‖ ^ 2 ∂P
    let V : ℝ := ((⨆ φ, J φ) - ⨅ φ, J φ) / ((⨆ φ, J φ) + ⨅ φ, J φ)
    (∀ φ : ℝ, J φ = I₁ + I₂ + 2 * (exp (-(↑φ * I)) * Γ).re ∧
      J φ = I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * ‖γ‖ * Real.cos (φ - arg γ)) ∧
    (‖γ‖ ≤ 1 ∧ (‖γ‖ = 1 ↔ ∃ c : ℂ, E₂ =ᵐ[P] fun ω => c * E₁ ω) ∧
      (γ = 0 ↔ Γ = 0) ∧ (γ = 0 → ∀ φ : ℝ, J φ = I₁ + I₂) ∧
      (Γ - m₁ * (starRingEnd ℂ) m₂ = 0 → (γ = 0 ↔ m₁ = 0 ∨ m₂ = 0))) ∧
    (IsGreatest (Set.range J) (I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * ‖γ‖) ∧
      IsLeast (Set.range J) (I₁ + I₂ - 2 * Real.sqrt (I₁ * I₂) * ‖γ‖) ∧
      V = 2 * Real.sqrt (I₁ * I₂) * ‖γ‖ / (I₁ + I₂)) ∧
    (V ≤ ‖γ‖ ∧ (V = ‖γ‖ ↔ I₁ = I₂ ∨ γ = 0) ∧ V ≤ 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁) ∧
      (‖γ‖ = 1 → V = 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁)) ∧
      (‖γ‖ = 1 → I₁ ≠ I₂ → V < 1)) := by
  let I₁ : ℝ := ∫ ω, ‖E₁ ω‖ ^ 2 ∂P
  let I₂ : ℝ := ∫ ω, ‖E₂ ω‖ ^ 2 ∂P
  let Γ : ℂ := ∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P
  let s : ℝ := Real.sqrt (I₁ * I₂)
  let γ : ℂ := Γ / (s : ℂ)
  let m₁ : ℂ := ∫ ω, E₁ ω ∂P
  let m₂ : ℂ := ∫ ω, E₂ ω ∂P
  let J : ℝ → ℝ := fun φ => ∫ ω, ‖E₁ ω + exp (↑φ * I) * E₂ ω‖ ^ 2 ∂P
  let V : ℝ := ((⨆ φ, J φ) - ⨅ φ, J φ) / ((⨆ φ, J φ) + ⨅ φ, J φ)
  let x := h₁.toLp E₁
  let y := h₂.toLp E₂
  have hx : I₁ = ‖x‖ ^ 2 := intensity_norm P E₁ h₁
  have hy : I₂ = ‖y‖ ^ 2 := intensity_norm P E₂ h₂
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hI₁ hI₂)
  have hs₀ : s ≠ 0 := ne_of_gt hs
  have hsℂ : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs₀
  have hsum : 0 < I₁ + I₂ := add_pos hI₁ hI₂
  have hsprod : s = ‖x‖ * ‖y‖ := by
    dsimp [s]
    rw [hx, hy, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hΓ : Γ = inner ℂ y x := mutual_inner P E₁ E₂ h₁ h₂
  have hγnorm : ‖γ‖ = ‖Γ‖ / s := by
    simp only [γ, norm_div, norm_real, Real.norm_of_nonneg hs.le]
  have hΓγ : Γ = (s : ℂ) * γ := by
    dsimp [γ]
    field_simp
  have hformula : ∀ φ : ℝ, J φ = I₁ + I₂ + 2 * (exp (-(↑φ * I)) * Γ).re ∧
      J φ = I₁ + I₂ + 2 * s * ‖γ‖ * Real.cos (φ - arg γ) := by
    intro φ
    have hfirst : J φ = I₁ + I₂ + 2 * (exp (-(↑φ * I)) * Γ).re :=
      intensity_add P E₁ E₂ h₁ h₂ φ
    refine ⟨hfirst, hfirst.trans ?_⟩
    rw [hΓγ]
    calc
      I₁ + I₂ + 2 * (exp (-(↑φ * I)) * ((s : ℂ) * γ)).re =
          I₁ + I₂ + 2 * s * (exp (-(↑φ * I)) * γ).re := by
        rw [mul_left_comm, re_ofReal_mul]
        ring
      _ = _ := by rw [phase_re]; ring
  have hbound : ‖γ‖ ≤ 1 := by
    rw [hγnorm, div_le_one hs]
    rw [hΓ, hsprod]
    simpa [mul_comm] using norm_inner_le_norm y x
  have hx₀ : x ≠ 0 := by
    intro h
    have hpos : 0 < I₁ := hI₁
    simp [hx, h] at hpos
  have hy₀ : y ≠ 0 := by
    intro h
    have hpos : 0 < I₂ := hI₂
    simp [hy, h] at hpos
  have hscalar : (∃ c : ℂ, y = c • x) ↔ ∃ c : ℂ, E₂ =ᵐ[P] fun ω => c * E₁ ω := by
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have heq := (h₂.toLp_eq_toLp_iff (h₁.const_smul c)).mp
        (hc.trans (MemLp.toLp_const_smul c h₁).symm)
      filter_upwards [heq] with ω hω
      simpa only [Pi.smul_apply, smul_eq_mul] using hω
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← MemLp.toLp_const_smul c h₁]
      exact (h₂.toLp_eq_toLp_iff (h₁.const_smul c)).mpr hc
  have hequal : ‖γ‖ = 1 ↔ ∃ c : ℂ, E₂ =ᵐ[P] fun ω => c * E₁ ω := by
    rw [hγnorm, div_eq_one_iff_eq hs₀, hΓ, norm_inner_symm, hsprod]
    rw [norm_inner_eq_norm_iff hx₀ hy₀]
    constructor
    · rintro ⟨c, _, hc⟩
      exact hscalar.mp ⟨c, hc⟩
    · intro h
      obtain ⟨c, hc⟩ := hscalar.mpr h
      refine ⟨c, ?_, hc⟩
      intro hc₀
      exact hy₀ (by simpa [hc₀] using hc)
  have hzero : γ = 0 ↔ Γ = 0 := by
    simp [γ, div_eq_zero_iff, hsℂ]
  have hconstant : γ = 0 → ∀ φ : ℝ, J φ = I₁ + I₂ := by
    intro hz φ
    simpa [hz] using (hformula φ).2
  have hcov : Γ - m₁ * (starRingEnd ℂ) m₂ = 0 →
      (γ = 0 ↔ m₁ = 0 ∨ m₂ = 0) := by
    intro h
    rw [hzero, sub_eq_zero.mp h, mul_eq_zero]
    simp
  have hA : 0 ≤ 2 * s * ‖γ‖ := by positivity
  have hmax : IsGreatest (Set.range J) (I₁ + I₂ + 2 * s * ‖γ‖) := by
    refine ⟨⟨arg γ, ?_⟩, ?_⟩
    · simpa using (hformula (arg γ)).2
    · rintro _ ⟨φ, rfl⟩
      rw [(hformula φ).2]
      have := mul_le_mul_of_nonneg_left (Real.cos_le_one (φ - arg γ)) hA
      linarith
  have hmin : IsLeast (Set.range J) (I₁ + I₂ - 2 * s * ‖γ‖) := by
    refine ⟨⟨arg γ + Real.pi, ?_⟩, ?_⟩
    · rw [(hformula (arg γ + Real.pi)).2]
      simp [sub_eq_add_neg]
    · rintro _ ⟨φ, rfl⟩
      rw [(hformula φ).2]
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (φ - arg γ)) hA
      linarith
  have hV : V = 2 * s * ‖γ‖ / (I₁ + I₂) := by
    dsimp [V]
    rw [iSup, iInf, hmax.csSup_eq, hmin.csInf_eq]
    ring_nf
    field_simp [ne_of_gt hsum]
    ring
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy₀
  have hamgm : 2 * s ≤ I₁ + I₂ := by
    rw [hsprod, hx, hy]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hamgm_eq : 2 * s = I₁ + I₂ ↔ I₁ = I₂ := by
    rw [hsprod, hx, hy]
    constructor
    · intro h
      have : ‖x‖ = ‖y‖ := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      rw [this]
    · intro h
      have : ‖x‖ = ‖y‖ := by nlinarith
      rw [this]
      ring
  have hVle : V ≤ ‖γ‖ := by
    rw [hV, div_le_iff₀ hsum]
    nlinarith [norm_nonneg γ]
  have hVeq : V = ‖γ‖ ↔ I₁ = I₂ ∨ γ = 0 := by
    rw [hV, div_eq_iff (ne_of_gt hsum)]
    constructor
    · intro h
      have : (2 * s - (I₁ + I₂)) * ‖γ‖ = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (hamgm_eq.mp (sub_eq_zero.mp h))
      · exact Or.inr (norm_eq_zero.mp h)
    · rintro (h | h)
      · nlinarith [hamgm_eq.mpr h]
      · simp [h]
  have hratio : 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁) = 2 * s / (I₁ + I₂) := by
    rw [hx, hy, hsprod, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have hratio_le : V ≤ 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁) := by
    rw [hratio, hV, div_le_div_iff_of_pos_right hsum]
    nlinarith
  have hratio_eq : ‖γ‖ = 1 → V = 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁) := by
    intro h
    rw [hratio, hV, h, mul_one]
  have hstrict : ‖γ‖ = 1 → I₁ ≠ I₂ → V < 1 := by
    intro h hne
    have hlt : 2 * s < I₁ + I₂ := lt_of_le_of_ne hamgm
      (fun heq => hne (hamgm_eq.mp heq))
    rw [hV, h, mul_one, div_lt_one hsum]
    exact hlt
  exact ⟨hformula, ⟨hbound, hequal, hzero, hconstant, hcov⟩,
    ⟨hmax, hmin, hV⟩, hVle, hVeq, hratio_le, hratio_eq, hstrict⟩

end MathlibExt.Physics
