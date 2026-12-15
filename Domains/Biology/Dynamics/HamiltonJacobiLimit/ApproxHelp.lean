/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ApproxBounds

/-!
# Calculus helpers for the approximate inequalities

Draft. One-sided maxima give signs of left derivatives; a `C¹` function on the plane has
partial derivatives along the axes, and is affine in the second variable up to `ε |Δ|` where its
second partial derivative is within `ε` of a constant.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Metric

namespace ApproxHelp

/-- A left maximum has a nonnegative left derivative. -/
theorem left_deriv_nonneg {g : ℝ → ℝ} {g' t τ : ℝ} (hτ : 0 < τ)
    (hd : HasDerivWithinAt g g' (Iic t) t) (hmax : ∀ u ∈ Icc (t - τ) t, g u ≤ g t) :
    0 ≤ g' := by
  have hd' : HasDerivWithinAt g g' (Iio t) t := hd.mono Iio_subset_Iic_self
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd'
  refine ge_of_tendsto hlim ?_
  have hmem : Ioo (t - τ) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with u hu
  have h1 := hmax u ⟨hu.1.le, hu.2.le⟩
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [hu.2])

/-- The partial derivative in the first variable. -/
theorem hasDerivAt_fst {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t y : ℝ) :
    HasDerivAt (fun s => ψ (s, y)) (fderiv ℝ ψ (t, y) (1, 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact ((hψ.differentiable one_ne_zero) (t, y)).hasFDerivAt.comp_hasDerivAt t h1

/-- The partial derivative in the second variable. -/
theorem hasDerivAt_snd {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t y : ℝ) :
    HasDerivAt (fun s => ψ (t, s)) (fderiv ℝ ψ (t, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  exact ((hψ.differentiable one_ne_zero) (t, y)).hasFDerivAt.comp_hasDerivAt y h1

/-- **Taylor in the second variable.** -/
theorem abs_sub_sub_le {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {ρ q ε : ℝ}
    (hε : ∀ ξ ∈ ball z ρ, |fderiv ℝ ψ ξ (0, 1) - q| ≤ ε) {t y₁ y₂ : ℝ}
    (h1 : (t, y₁) ∈ ball z ρ) (h2 : (t, y₂) ∈ ball z ρ) :
    |ψ (t, y₂) - ψ (t, y₁) - q * (y₂ - y₁)| ≤ ε * |y₂ - y₁| := by
  set g : ℝ → ℝ := fun s => ψ (t, s) - q * s
  have hseg : ∀ s ∈ uIcc y₁ y₂, (t, s) ∈ ball z ρ := by
    intro s hs
    have hconv := convex_ball z ρ
    obtain ⟨a, ha0, ha1, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ s = y₁ + a * (y₂ - y₁) := by
      rcases le_total y₁ y₂ with h | h
      · rw [uIcc_of_le h] at hs
        rcases eq_or_lt_of_le h with he | hlt
        · exact ⟨0, le_rfl, zero_le_one, by rw [he] at hs ⊢; linarith [hs.1, hs.2]⟩
        · refine ⟨(s - y₁) / (y₂ - y₁), div_nonneg (by linarith [hs.1]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hs.2]), by field_simp; ring⟩
      · rw [uIcc_of_ge h] at hs
        rcases eq_or_lt_of_le h with he | hlt
        · exact ⟨0, le_rfl, zero_le_one, by rw [he] at hs ⊢; linarith [hs.1, hs.2]⟩
        · refine ⟨(y₁ - s) / (y₁ - y₂), div_nonneg (by linarith [hs.2]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hs.1]), by field_simp; ring⟩
    have := hconv h1 h2 (sub_nonneg.2 ha1) ha0 (by ring : (1 - a) + a = 1)
    convert this using 1
    ext <;> simp <;> ring
  have hderiv : ∀ s ∈ uIcc y₁ y₂, HasDerivWithinAt g (fderiv ℝ ψ (t, s) (0, 1) - q)
      (uIcc y₁ y₂) s := fun s _ =>
    ((hasDerivAt_snd hψ t s).sub ((hasDerivAt_id s).const_mul q) |>.congr_deriv
      (by simp)).hasDerivWithinAt
  have hbound : ∀ s ∈ uIcc y₁ y₂, ‖fderiv ℝ ψ (t, s) (0, 1) - q‖ ≤ ε := fun s hs => by
    rw [Real.norm_eq_abs]; exact hε _ (hseg s hs)
  have := (convex_uIcc y₁ y₂).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    left_mem_uIcc right_mem_uIcc
  simp only [g, Real.norm_eq_abs] at this
  rw [show ψ (t, y₂) - ψ (t, y₁) - q * (y₂ - y₁) = ψ (t, y₂) - q * y₂ - (ψ (t, y₁) - q * y₁)
    by ring]
  exact this

end ApproxHelp

end WantedExt.Biology.HamiltonJacobiLimitWanted
