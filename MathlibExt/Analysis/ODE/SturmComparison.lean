/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sturm-type comparison for squared norms

Let `w, ψ, P : ℝ → ℝ` satisfy `w' = 2 ψ` and `ψ' = P` on `(0, b)`, with `w` continuous from the
right at `0`, `ψ` having right derivative `P (0)` at `0`, and `w (0) = ψ (0) = 0`: this is the
situation of `w = ‖J‖ ^ 2`, `ψ = ⟪J', J⟫` for a curve `J` on `[0, b)` with `J (0) = 0`. Let `σ`
satisfy `σ' = τ` on `(0, b)`, have right derivative `τ (0) = 1` at `0`, `σ (0) = 0` and `σ > 0` on
`(0, b)`. This file compares `w` with `σ ^ 2 P (0)`.

## Main results

* `monotoneOn_div_sq_of_energy_inequality`: if moreover `τ' = -κ σ` on `(0, b)`, `τ` is continuous
  from the right at `0`, `w > 0` on `(0, b)`, and for some `E : ℝ → ℝ` the inequalities
  `ψ ^ 2 ≤ w E` and `E - κ w ≤ P` hold on `(0, b)`, then `w / σ ^ 2` is monotone on `(0, b)`;
  `sq_mul_le_of_energy_inequality` deduces `σ (t) ^ 2 P (0) ≤ w (t)` there. Since `w > 0`, the two
  inequalities together amount to `ψ ^ 2 ≤ w (P + κ w)`; the form with `E` is the one a Jacobi
  field provides (`E = ‖J'‖ ^ 2`).
* `antitoneOn_div_sq_of_mul_sub_mul_nonpos`: if `σ ψ - τ w ≤ 0` on `(0, b)`, then `w / σ ^ 2` is
  antitone on `(0, b)`; `le_sq_mul_of_mul_sub_mul_nonpos` deduces `w (t) ≤ σ (t) ^ 2 P (0)`.
* `tendsto_div_sq_nhdsGT_zero_of_hasDerivWithinAt`: `w (s) / σ (s) ^ 2 → P (0)` as `s → 0⁺`.

These are scalar inputs for a Jacobi field comparison (a Rauch-type comparison); the proofs are
real analysis only.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Theorem 11.9 (the
  scalar estimates in its proof).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology

variable {w ψ P E σ τ : ℝ → ℝ} {κ b : ℝ}

/-- **Second-order behaviour at `0`.** Let `0 < b`, let `w' = 2 ψ` on `(0, b)` with `w` continuous
from the right at `0`, let `ψ` have right derivative `P (0)` at `0` and `σ` right derivative `1` at
`0`, with `w (0) = ψ (0) = σ (0) = 0` and `σ ≠ 0` on `(0, b)`. Then `w (s) / σ (s) ^ 2 → P (0)` as
`s → 0⁺`. -/
theorem tendsto_div_sq_nhdsGT_zero_of_hasDerivWithinAt (hb : 0 < b)
    (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s) (hw₀ : ContinuousWithinAt w (Ici 0) 0)
    (hψ₀ : HasDerivWithinAt ψ (P 0) (Ici 0) 0) (hσ₀ : HasDerivWithinAt σ 1 (Ici 0) 0)
    (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0) (hσ0 : σ 0 = 0) (hσne : ∀ s ∈ Ioo 0 b, σ s ≠ 0) :
    Tendsto (fun s ↦ w s / σ s ^ 2) (𝓝[>] 0) (𝓝 (P 0)) := by
  -- `w (s) / s ^ 2 → P 0` by l'Hôpital's rule
  have hψs : Tendsto (fun s ↦ ψ s / s) (𝓝[>] 0) (𝓝 (P 0)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hψ₀
    rw [Ici_sdiff_left] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [slope_def_field, hψ0]
  have hw0' : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have := (hw₀.mono Ioi_subset_Ici_self).tendsto
    rwa [hw0] at this
  have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hws : Tendsto (fun s ↦ w s / s ^ 2) (𝓝[>] 0) (𝓝 (P 0)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo hb (fun s hs ↦ hw s hs)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s) (fun s hs ↦ by
        have : 0 < s := hs.1
        positivity) hw0' hsq (hψs.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    field_simp
  -- `σ (s) / s → 1`
  have hσs : Tendsto (fun s ↦ σ s / s) (𝓝[>] 0) (𝓝 1) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hσ₀
    rw [Ici_sdiff_left] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [slope_def_field, hσ0]
  have h := hws.div (hσs.pow 2) (by norm_num)
  rw [one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hb] with s (hs : 0 < s) hsb
  have := hσne s hsb
  simp only [Pi.div_apply]
  field_simp

/-- Derivative of `w / σ ^ 2` where `σ ≠ 0`: it is `2 (σ ψ - τ w) / σ ^ 3`. -/
private lemma hasDerivAt_div_sq {s : ℝ} (hw : HasDerivAt w (2 * ψ s) s)
    (hσ : HasDerivAt σ (τ s) s) (hσs : σ s ≠ 0) :
    HasDerivAt (fun s ↦ w s / σ s ^ 2) (2 * (σ s * ψ s - τ s * w s) / σ s ^ 3) s := by
  convert hw.div (hσ.pow 2) (pow_ne_zero 2 hσs) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Monotone ratio under an energy inequality.** Let `w' = 2 ψ`, `ψ' = P`, `σ' = τ` and
`τ' = -κ σ` on `(0, b)`, with `w` and `τ` continuous from the right at `0`, `w (0) = 0`,
`τ (0) = 1`, `σ > 0` and `w > 0` on `(0, b)`. If for some `E` the inequalities `ψ ^ 2 ≤ w E` and
`E - κ w ≤ P` hold on `(0, b)` (together equivalent to `ψ ^ 2 ≤ w (P + κ w)`, since `w > 0`), then
`w / σ ^ 2` is monotone on `(0, b)`. -/
theorem monotoneOn_div_sq_of_energy_inequality
    (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s) (hψ : ∀ s ∈ Ioo 0 b, HasDerivAt ψ (P s) s)
    (hσ : ∀ s ∈ Ioo 0 b, HasDerivAt σ (τ s) s) (hτ : ∀ s ∈ Ioo 0 b, HasDerivAt τ (-κ * σ s) s)
    (hw₀ : ContinuousWithinAt w (Ici 0) 0) (hτ₀ : ContinuousWithinAt τ (Ici 0) 0)
    (hw0 : w 0 = 0) (hτ0 : τ 0 = 1) (hσpos : ∀ s ∈ Ioo 0 b, 0 < σ s)
    (hwpos : ∀ s ∈ Ioo 0 b, 0 < w s) (hcs : ∀ s ∈ Ioo 0 b, ψ s ^ 2 ≤ w s * E s)
    (hP : ∀ s ∈ Ioo 0 b, E s - κ * w s ≤ P s) :
    MonotoneOn (fun s ↦ w s / σ s ^ 2) (Ioo 0 b) := by
  set A : ℝ → ℝ := fun s ↦ σ s * ψ s - τ s * w s
  -- `A / √w` is monotone on `(0, b)`
  have hB : MonotoneOn (fun s ↦ A s / √(w s)) (Ioo 0 b) := by
    have hd : ∀ s ∈ Ioo 0 b, HasDerivAt (fun s ↦ A s / √(w s))
        (((τ s * ψ s + σ s * P s) - (-κ * σ s * w s + τ s * (2 * ψ s))) / √(w s) -
          A s * (2 * ψ s / (2 * √(w s))) / √(w s) ^ 2) s := fun s hs ↦ by
      have hA := ((hσ s hs).mul (hψ s hs)).sub ((hτ s hs).mul (hw s hs))
      have hsq := (hw s hs).sqrt (hwpos s hs).ne'
      convert hA.div hsq (Real.sqrt_pos.mpr (hwpos s hs)).ne' using 1
      simp only [Pi.sub_apply, Pi.mul_apply, A]
      have hr : √(w s) ≠ 0 := (Real.sqrt_pos.mpr (hwpos s hs)).ne'
      field_simp
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 b)
      (f' := fun s ↦ ((τ s * ψ s + σ s * P s) - (-κ * σ s * w s + τ s * (2 * ψ s))) / √(w s) -
          A s * (2 * ψ s / (2 * √(w s))) / √(w s) ^ 2)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Ioo] at hs ⊢
      exact (hd s hs).hasDerivWithinAt
    · rw [interior_Ioo] at hs
      have hw := hwpos s hs
      have hσ := hσpos s hs
      have hr := Real.sqrt_pos.mpr hw
      have hrr : √(w s) ^ 2 = w s := Real.sq_sqrt hw.le
      have hkey : A s * ψ s ≤
          ((τ s * ψ s + σ s * P s) - (-κ * σ s * w s + τ s * (2 * ψ s))) * w s := by
        have h1 := hcs s hs
        have h2 := hP s hs
        simp only [A]
        nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hσ.le hw.le)]
      have : ((τ s * ψ s + σ s * P s) - (-κ * σ s * w s + τ s * (2 * ψ s))) / √(w s) -
          A s * (2 * ψ s / (2 * √(w s))) / √(w s) ^ 2 =
          (((τ s * ψ s + σ s * P s) - (-κ * σ s * w s + τ s * (2 * ψ s))) * w s - A s * ψ s) /
            (√(w s) * w s) := by
        rw [hrr]
        field_simp
      rw [this]
      exact div_nonneg (by linarith) (by positivity)
  -- hence `A ≥ 0` on `(0, b)`: otherwise `ψ < 0` near `0`, and `w` would decrease from `w 0 = 0`
  have hA : ∀ s ∈ Ioo 0 b, 0 ≤ A s := by
    intro s₁ hs₁
    by_contra! hneg
    set c := A s₁ / √(w s₁)
    have hc : c < 0 := div_neg_of_neg_of_pos hneg (Real.sqrt_pos.mpr (hwpos s₁ hs₁))
    have hle : ∀ s ∈ Ioc 0 s₁, A s ≤ c * √(w s) := fun s hs ↦ by
      have hsb : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_lt hs₁.2⟩
      have h := hB hsb hs₁ hs.2
      have hr := Real.sqrt_pos.mpr (hwpos s hsb)
      rwa [div_le_iff₀ hr] at h
    -- near `0`, `τ √w < -c`
    have hτw : Tendsto (fun s ↦ τ s * √(w s)) (𝓝[>] 0) (𝓝 0) := by
      have hτc : Tendsto τ (𝓝[>] 0) (𝓝 1) := by
        have := (hτ₀.mono Ioi_subset_Ici_self).tendsto
        rwa [hτ0] at this
      have hwc : Tendsto (fun s ↦ √(w s)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          (hw₀.mono Ioi_subset_Ici_self)).tendsto
        rwa [Function.comp_apply, hw0, Real.sqrt_zero] at this
      simpa using hτc.mul hwc
    obtain ⟨s₂, hs₂, hs₂sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hτw.eventually (gt_mem_nhds (neg_pos.mpr hc))).and (Ioo_mem_nhdsGT hs₁.1))
    -- on `(0, s₂)`, `ψ < 0`
    have hψneg : ∀ s ∈ Ioo 0 s₂, ψ s < 0 := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := hs₂sub hs
      have hsb : s ∈ Ioo 0 b := ⟨h2.1, h2.2.trans hs₁.2⟩
      have hr := Real.sqrt_pos.mpr (hwpos s hsb)
      have h3 := hle s ⟨h2.1, h2.2.le⟩
      have h4 : σ s * ψ s < 0 := by
        have : τ s * w s = τ s * √(w s) * √(w s) := by
          rw [mul_assoc, Real.mul_self_sqrt (hwpos s hsb).le]
        simp only [A] at h3
        nlinarith
      exact neg_of_mul_neg_right h4 (hσpos s hsb).le
    have hs₂0 : 0 < s₂ := hs₂
    have hs₂b : s₂ ≤ b := by
      by_contra! h
      have := (hs₂sub ⟨by linarith [hs₁.1, hs₁.2], h⟩).2.2
      linarith [hs₁.2]
    have hanti : AntitoneOn w (Icc 0 (s₂ / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := fun s ↦ 2 * ψ s)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_) fun s hs ↦ ?_
      · rcases hs.1.eq_or_lt with rfl | hs0
        · exact hw₀.mono Icc_subset_Ici_self
        · exact (hw s ⟨hs0, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs ⊢
        exact (hw s ⟨hs.1, by linarith [hs.2]⟩).hasDerivWithinAt
      · rw [interior_Icc] at hs
        linarith [hψneg s ⟨hs.1, by linarith [hs.2]⟩]
    have h := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (0 : ℝ) ≤ s₂ / 2)
    rw [hw0] at h
    linarith [hwpos (s₂ / 2) ⟨by linarith, by linarith⟩]
  -- `w / σ ^ 2` has derivative `2 A / σ ^ 3 ≥ 0`
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 b)
    (f' := fun s ↦ 2 * (σ s * ψ s - τ s * w s) / σ s ^ 3)
    (fun s hs ↦ (hasDerivAt_div_sq (hw s hs) (hσ s hs)
      (hσpos s hs).ne').continuousAt.continuousWithinAt) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [interior_Ioo] at hs ⊢
    exact (hasDerivAt_div_sq (hw s hs) (hσ s hs) (hσpos s hs).ne').hasDerivWithinAt
  · rw [interior_Ioo] at hs
    have := hσpos s hs
    exact div_nonneg (mul_nonneg zero_le_two (hA s hs)) (by positivity)

/-- **Lower bound under an energy inequality.** Let `w' = 2 ψ`, `ψ' = P`, `σ' = τ` and
`τ' = -κ σ` on `(0, b)`, with `w` and `τ` continuous from the right at `0`, `ψ` and `σ` having
right derivatives `P (0)` and `τ (0)` at `0`, `w (0) = ψ (0) = σ (0) = 0`, `τ (0) = 1`, `σ > 0` and
`w > 0` on `(0, b)`. If for some `E` the inequalities `ψ ^ 2 ≤ w E` and `E - κ w ≤ P` hold on
`(0, b)`, then `σ (t) ^ 2 P (0) ≤ w (t)` for every `t ∈ (0, b)`. -/
theorem sq_mul_le_of_energy_inequality
    (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s) (hψ : ∀ s ∈ Ioo 0 b, HasDerivAt ψ (P s) s)
    (hσ : ∀ s ∈ Ioo 0 b, HasDerivAt σ (τ s) s) (hτ : ∀ s ∈ Ioo 0 b, HasDerivAt τ (-κ * σ s) s)
    (hw₀ : ContinuousWithinAt w (Ici 0) 0) (hψ₀ : HasDerivWithinAt ψ (P 0) (Ici 0) 0)
    (hσ₀ : HasDerivWithinAt σ (τ 0) (Ici 0) 0) (hτ₀ : ContinuousWithinAt τ (Ici 0) 0)
    (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0) (hσ0 : σ 0 = 0) (hτ0 : τ 0 = 1)
    (hσpos : ∀ s ∈ Ioo 0 b, 0 < σ s) (hwpos : ∀ s ∈ Ioo 0 b, 0 < w s)
    (hcs : ∀ s ∈ Ioo 0 b, ψ s ^ 2 ≤ w s * E s) (hP : ∀ s ∈ Ioo 0 b, E s - κ * w s ≤ P s) :
    ∀ t ∈ Ioo 0 b, σ t ^ 2 * P 0 ≤ w t := by
  intro t ht
  have hmono := monotoneOn_div_sq_of_energy_inequality hw hψ hσ hτ hw₀ hτ₀ hw0 hτ0 hσpos hwpos
    hcs hP
  have hlim := tendsto_div_sq_nhdsGT_zero_of_hasDerivWithinAt (ht.1.trans ht.2) hw hw₀ hψ₀
    (hτ0 ▸ hσ₀) hw0 hψ0 hσ0 fun s hs ↦ (hσpos s hs).ne'
  have hle : P 0 ≤ w t / σ t ^ 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hmono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  have := hσpos t ht
  rwa [le_div_iff₀ (by positivity), mul_comm] at hle

/-- **Antitone ratio under a Riccati-type bound.** Let `w' = 2 ψ` and `σ' = τ` on `(0, b)`, with
`σ > 0` on `(0, b)`. If `σ ψ - τ w ≤ 0` on `(0, b)`, then `w / σ ^ 2` is antitone on `(0, b)`. -/
theorem antitoneOn_div_sq_of_mul_sub_mul_nonpos (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s)
    (hσ : ∀ s ∈ Ioo 0 b, HasDerivAt σ (τ s) s) (hσpos : ∀ s ∈ Ioo 0 b, 0 < σ s)
    (hA : ∀ s ∈ Ioo 0 b, σ s * ψ s - τ s * w s ≤ 0) :
    AntitoneOn (fun s ↦ w s / σ s ^ 2) (Ioo 0 b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 b)
    (f' := fun s ↦ 2 * (σ s * ψ s - τ s * w s) / σ s ^ 3)
    (fun s hs ↦ (hasDerivAt_div_sq (hw s hs) (hσ s hs)
      (hσpos s hs).ne').continuousAt.continuousWithinAt) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [interior_Ioo] at hs ⊢
    exact (hasDerivAt_div_sq (hw s hs) (hσ s hs) (hσpos s hs).ne').hasDerivWithinAt
  · rw [interior_Ioo] at hs
    have := hσpos s hs
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hA s hs]) (by positivity)

/-- **Upper bound under a Riccati-type bound.** Let `w' = 2 ψ` and `σ' = τ` on `(0, b)`, with `w`
continuous from the right at `0`, `ψ` and `σ` having right derivatives `P (0)` and `τ (0)` at `0`,
`w (0) = ψ (0) = σ (0) = 0`, `τ (0) = 1` and `σ > 0` on `(0, b)`. If `σ ψ - τ w ≤ 0` on `(0, b)`,
then `w (t) ≤ σ (t) ^ 2 P (0)` for every `t ∈ (0, b)`. -/
theorem le_sq_mul_of_mul_sub_mul_nonpos (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s)
    (hσ : ∀ s ∈ Ioo 0 b, HasDerivAt σ (τ s) s) (hw₀ : ContinuousWithinAt w (Ici 0) 0)
    (hψ₀ : HasDerivWithinAt ψ (P 0) (Ici 0) 0) (hσ₀ : HasDerivWithinAt σ (τ 0) (Ici 0) 0)
    (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0) (hσ0 : σ 0 = 0) (hτ0 : τ 0 = 1)
    (hσpos : ∀ s ∈ Ioo 0 b, 0 < σ s) (hA : ∀ s ∈ Ioo 0 b, σ s * ψ s - τ s * w s ≤ 0) :
    ∀ t ∈ Ioo 0 b, w t ≤ σ t ^ 2 * P 0 := by
  intro t ht
  have hanti := antitoneOn_div_sq_of_mul_sub_mul_nonpos hw hσ hσpos hA
  have hlim := tendsto_div_sq_nhdsGT_zero_of_hasDerivWithinAt (ht.1.trans ht.2) hw hw₀ hψ₀
    (hτ0 ▸ hσ₀) hw0 hψ0 hσ0 fun s hs ↦ (hσpos s hs).ne'
  have hle : w t / σ t ^ 2 ≤ P 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  have := hσpos t ht
  rwa [div_le_iff₀ (by positivity), mul_comm] at hle
