/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.EarthScience.SeismicRays
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Brewster's angle and Fresnel reflection -/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

namespace WantedExt.Physics

/-- For a planar interface between lossless nonmagnetic dielectrics with positive unequal
refractive indices, let the incidence and refraction angles, measured from the normal, lie in
`[0, π / 2)` and satisfy Snell's law without total internal reflection. With the Fresnel amplitude
coefficients `r_s` and `r_p` below, the perpendicular polarization always has nonzero reflection,
while the in-plane polarization has zero reflection exactly when `tan θ₁ = n₂ / n₁`, equivalently
when `θ₁ + θ₂ = π / 2`, so the reflected and refracted rays are perpendicular. At normal incidence
both reflectances, the squares of the real amplitude coefficients, equal `fresnelR n₁ n₂ ^ 2`.
The numerator convention for `r_p` is `n₂ * cos θ₁ - n₁ * cos θ₂`.
The hypothesis `n₁ * sin θ₁ < n₂` (no total internal reflection) is the source's; it follows from
Snell's law with `θ₂ < π / 2`, so the proof does not use it.

Snell's law from stationary travel time is provided by `EarthScience.snell_from_stationary`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New
Millennium Edition (Basic Books, 2010), Vol. I, Section 33-6, and Vol. II, Section 33-4,
Eqs. (33.51), (33.53), (33.55); L. Lundström, P. Jansson and J. Larsson, *Formulas and theory
for SK2300 Optical Physics*, KTH (2 September 2014), Sessions 2 and 5. -/
public theorem brewsterAngle_fresnelReflection {n₁ n₂ θ₁ θ₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hne : n₁ ≠ n₂)
    (hθ₁ : θ₁ ∈ Set.Ico 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Ico 0 (Real.pi / 2))
    (hsnell : snell n₁ n₂ θ₁ θ₂) (_htrans : n₁ * Real.sin θ₁ < n₂) :
    let r_s : ℝ := (n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) /
      (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂)
    let r_p : ℝ := (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) /
      (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂)
    r_s ≠ 0 ∧
    (r_p = 0 ↔ Real.tan θ₁ = n₂ / n₁) ∧
    (Real.tan θ₁ = n₂ / n₁ ↔ θ₁ + θ₂ = Real.pi / 2) ∧
    (θ₁ = 0 → r_s ^ 2 = fresnelR n₁ n₂ ^ 2 ∧ r_p ^ 2 = fresnelR n₁ n₂ ^ 2) := by
  intro r_s r_p
  have hc₁ : 0 < Real.cos θ₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
  have hc₂ : 0 < Real.cos θ₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩
  have hs₂ : 0 ≤ Real.sin θ₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₂.1 (by linarith [hθ₂.2, Real.pi_pos])
  have hsn : n₁ * Real.sin θ₁ = n₂ * Real.sin θ₂ := hsnell
  have hp₁ := Real.sin_sq_add_cos_sq θ₁
  have hp₂ := Real.sin_sq_add_cos_sq θ₂
  -- Unequal indices have unequal squares.
  have hsq : n₂ ^ 2 - n₁ ^ 2 ≠ 0 := by
    intro h
    have h' : (n₂ - n₁) * (n₂ + n₁) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h' | h'
    · exact hne (by linarith)
    · linarith
  -- The ray condition `θ₁ + θ₂ = π / 2` is `sin θ₂ = cos θ₁`.
  have hsum : θ₁ + θ₂ = Real.pi / 2 ↔ Real.sin θ₂ = Real.cos θ₁ := by
    constructor
    · intro h
      rw [show θ₂ = Real.pi / 2 - θ₁ by linarith, Real.sin_pi_div_two_sub]
    · intro h
      rw [← Real.sin_pi_div_two_sub] at h
      have := Real.injOn_sin ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2]⟩
        ⟨by linarith [hθ₁.2, Real.pi_pos], by linarith [hθ₁.1]⟩ h
      linarith
  -- By Snell's law, `tan θ₁ = n₂ / n₁` is also `sin θ₂ = cos θ₁`.
  have htan : Real.tan θ₁ = n₂ / n₁ ↔ Real.sin θ₂ = Real.cos θ₁ := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc₁.ne' hn₁.ne']
    constructor
    · intro h
      exact mul_left_cancel₀ hn₂.ne' (by linear_combination h - hsn)
    · intro h
      linear_combination hsn + n₂ * h
  refine ⟨?_, ?_, htan.trans hsum.symm, ?_⟩
  · -- `r_s = 0` would give `n₁ cos θ₁ = n₂ cos θ₂`, hence `n₁ ^ 2 = n₂ ^ 2`.
    have hden : 0 < n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂ := by positivity
    intro h
    rcases div_eq_zero_iff.1 h with h | h
    · apply hsq
      linear_combination (-(n₁ * Real.sin θ₁) - n₂ * Real.sin θ₂) * hsn +
        (-(n₁ * Real.cos θ₁) - n₂ * Real.cos θ₂) * h - n₂ ^ 2 * hp₂ + n₁ ^ 2 * hp₁
    · linarith
  · have hden : 0 < n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂ := by positivity
    rw [htan]
    constructor
    · intro h
      have hnum : n₂ * Real.cos θ₁ = n₁ * Real.cos θ₂ := by
        rcases div_eq_zero_iff.1 h with h | h
        · linarith
        · linarith
      -- Squaring both relations and using `sin ^ 2 + cos ^ 2 = 1` gives `cos θ₁ ^ 2 = sin θ₂ ^ 2`.
      have hXY : (n₂ ^ 2 - n₁ ^ 2) * (Real.cos θ₁ ^ 2 - Real.sin θ₂ ^ 2) = 0 := by
        linear_combination (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂) * hnum +
          (n₁ * Real.sin θ₁ + n₂ * Real.sin θ₂) * hsn + n₁ ^ 2 * (hp₂ - hp₁)
      have hc : Real.cos θ₁ ^ 2 - Real.sin θ₂ ^ 2 = 0 := (mul_eq_zero.1 hXY).resolve_left hsq
      have hc' : (Real.cos θ₁ - Real.sin θ₂) * (Real.cos θ₁ + Real.sin θ₂) = 0 := by
        linear_combination hc
      rcases mul_eq_zero.1 hc' with h' | h'
      · linarith
      · linarith
    · intro h
      have hθ₂ : θ₂ = Real.pi / 2 - θ₁ := by linarith [hsum.2 h]
      have hcos : Real.cos θ₂ = Real.sin θ₁ := by rw [hθ₂, Real.cos_pi_div_two_sub]
      change (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) / (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂) = 0
      rw [div_eq_zero_iff]
      left
      rw [hcos]
      linear_combination -hsn - n₂ * h
  · -- At normal incidence Snell's law forces `θ₂ = 0`.
    intro h0
    have hsin : Real.sin θ₂ = 0 := by
      rw [h0, Real.sin_zero, mul_zero] at hsn
      exact (mul_eq_zero.1 hsn.symm).resolve_left hn₂.ne'
    have h20 : θ₂ = 0 := by
      have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ₂.1, Real.pi_pos])
        (by linarith [hθ₂.2, Real.pi_pos])).1 hsin
      exact this
    change ((n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) / (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂)) ^ 2 =
        fresnelR n₁ n₂ ^ 2 ∧
      ((n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) / (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂)) ^ 2 =
        fresnelR n₁ n₂ ^ 2
    rw [h0, h20, Real.cos_zero, fresnelR]
    constructor
    · ring
    · rw [show n₂ * 1 - n₁ * 1 = -(n₁ - n₂) by ring, show n₂ * 1 + n₁ * 1 = n₁ + n₂ by ring,
        neg_div, neg_sq]

end WantedExt.Physics
