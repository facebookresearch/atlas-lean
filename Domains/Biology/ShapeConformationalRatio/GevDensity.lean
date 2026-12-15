/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.GevCore

/-! # The generalized extreme value density with positive shape

For `0 < ξ ≤ 1`, `σ > 0` and `μ`, `gev ξ σ μ` is the density
`σ⁻¹ t ^ (-1 - 1/ξ) exp (-t ^ (-1/ξ))`, `t = 1 + ξ (x - μ)/σ > 0` (zero otherwise). -/

@[expose] public section

open MeasureTheory Filter Topology Real

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

theorem integral_affine (f : ℝ → ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ∫ z, f (α * z + β) = |α⁻¹| * ∫ t, f t := by
  have h1 : ∫ z, f (α * z + β) = ∫ z, (fun w => f (α * w)) (z + β / α) := by
    congr 1; funext z; congr 1; field_simp
  rw [h1, integral_add_right_eq_self (fun w => f (α * w)) (β / α)]
  rw [Measure.integral_comp_mul_left f α]; simp

theorem integrable_affine {f : ℝ → ℝ} (hf : Integrable f) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    Integrable (fun z => f (α * z + β)) := by
  have h1 : Integrable (fun w => f (α * w)) := hf.comp_mul_left' hα
  have := h1.comp_add_right (β / α)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only; congr 1; field_simp

/- The GEV density with shape `ξ`, scale `σ` and location `μ`. -/
def gev (ξ σ μ x : ℝ) : ℝ := (1 / σ) * gc ξ (ξ / σ * x + (1 - ξ * μ / σ))

/- Its derivative. -/
def gev' (ξ σ μ x : ℝ) : ℝ := (1 / σ) * ((ξ / σ) * gc' ξ (ξ / σ * x + (1 - ξ * μ / σ)))

variable {ξ σ μ : ℝ}

theorem hasDerivAt_gev (hξ : 0 < ξ) (x : ℝ) : HasDerivAt (gev ξ σ μ) (gev' ξ σ μ x) x := by
  have h1 : HasDerivAt (fun x => ξ / σ * x + (1 - ξ * μ / σ)) (ξ / σ) x := by
    simpa using ((hasDerivAt_id' x).const_mul (ξ / σ)).add_const (1 - ξ * μ / σ)
  have h2 := (hasDerivAt_gc hξ _).comp x h1
  have := h2.const_mul (1 / σ)
  exact this.congr_deriv (by unfold gev'; ring)

theorem measurable_gev (hξ : 0 < ξ) : Measurable (gev ξ σ μ) :=
  (continuous_iff_continuousAt.2 fun t => (hasDerivAt_gev hξ t).continuousAt).measurable

theorem gev'_eq_deriv (hξ : 0 < ξ) : gev' ξ σ μ = deriv (gev ξ σ μ) := by
  funext t; exact (hasDerivAt_gev hξ t).deriv.symm

theorem measurable_gev' (hξ : 0 < ξ) : Measurable (gev' ξ σ μ) := by
  rw [gev'_eq_deriv hξ]; exact measurable_deriv _

theorem gev_nonneg (hσ : 0 < σ) (x : ℝ) : 0 ≤ gev ξ σ μ x := by
  unfold gev gc
  split_ifs
  · positivity
  · simp

theorem abs_gev_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (x : ℝ) : |gev ξ σ μ x| ≤ 25 / σ := by
  unfold gev
  rw [abs_mul, abs_of_pos (one_div_pos.2 hσ)]
  calc _ ≤ 1 / σ * 25 := mul_le_mul_of_nonneg_left (abs_gc_le _ hξ hξ1) (by positivity)
    _ = _ := by ring

theorem abs_gev'_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (x : ℝ) :
    |gev' ξ σ μ x| ≤ 1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ))) := by
  unfold gev'
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hσ), abs_of_pos (by positivity : 0 < ξ / σ)]
  calc 1 / σ * (ξ / σ * |gc' ξ _|) ≤ 1 / σ * (ξ / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)))) := by
        gcongr; exact abs_gc'_le _ hξ hξ1
    _ = _ := by ring


theorem mul_gev'_eq (hσ : 0 < σ) (_hξ : 0 < ξ) (x : ℝ) :
    x * gev' ξ σ μ x = (1 / σ) * ((ξ / σ * x + (1 - ξ * μ / σ)) - (1 - ξ * μ / σ)) *
      gc' ξ (ξ / σ * x + (1 - ξ * μ / σ)) := by
  unfold gev'; field_simp; ring

theorem integrable_gev (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : Integrable (gev ξ σ μ) :=
  (integrable_affine (integrable_gc hξ hξ1) (by positivity) _).const_mul (1 / σ)

theorem integrable_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : Integrable (gev' ξ σ μ) :=
  ((integrable_affine (integrable_gc' hξ hξ1) (by positivity) _).const_mul (ξ / σ)).const_mul (1 /
      σ)

theorem integrable_mul_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) :
    Integrable (fun x => x * gev' ξ σ μ x) := by
  have h : Integrable (fun t => (t - (1 - ξ * μ / σ)) * gc' ξ t) :=
    (integrable_mul_gc' hξ hξ1).sub ((integrable_gc' hξ hξ1).const_mul (1 - ξ * μ / σ)) |>.congr
      (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have := (integrable_affine h (by positivity : ξ / σ ≠ 0) (1 - ξ * μ / σ)).const_mul (1 / σ)
  refine this.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [mul_gev'_eq hσ hξ]; ring

theorem abs_mul_gev'_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (x : ℝ) :
    |x * gev' ξ σ μ x| ≤ 1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) +
      |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ)))) := by
  rw [mul_gev'_eq hσ hξ]
  set τ := ξ / σ * x + (1 - ξ * μ / σ)
  have h1 := abs_mul_gc'_le τ hξ hξ1
  have h2 := abs_gc'_le τ hξ hξ1
  have : (1 / σ) * (τ - (1 - ξ * μ / σ)) * gc' ξ τ =
      (1 / σ) * (τ * gc' ξ τ - (1 - ξ * μ / σ) * gc' ξ τ) := by ring
  rw [this, abs_mul, abs_of_pos (one_div_pos.2 hσ)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
  rw [abs_mul (1 - ξ * μ / σ)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

theorem integral_gev (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : ∫ x, gev ξ σ μ x = 1 := by
  have : ∫ x, gev ξ σ μ x = (1 / σ) * ∫ x, gc ξ (ξ / σ * x + (1 - ξ * μ / σ)) := by
    unfold gev; rw [integral_const_mul]
  rw [this, integral_affine _ (by positivity) _, integral_gc hξ hξ1]
  have : |(ξ / σ)⁻¹| = σ / ξ := by
    rw [inv_div]; exact abs_of_pos (by positivity)
  rw [this]; field_simp

theorem integral_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : ∫ x, gev' ξ σ μ x = 0 := by
  have : ∫ x, gev' ξ σ μ x =
      (1 / σ) * ((ξ / σ) * ∫ x, gc' ξ (ξ / σ * x + (1 - ξ * μ / σ))) := by
    unfold gev'; rw [integral_const_mul, integral_const_mul]
  rw [this, integral_affine _ (by positivity) _, integral_gc'_eq hξ hξ1]; simp

theorem integral_mul_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) :
    ∫ x, x * gev' ξ σ μ x = -1 := by
  set β := 1 - ξ * μ / σ
  have e : ∫ x, x * gev' ξ σ μ x =
      (1 / σ) * ∫ x, (fun t => (t - β) * gc' ξ t) (ξ / σ * x + β) := by
    rw [← integral_const_mul]
    congr 1; funext x; rw [mul_gev'_eq hσ hξ]; simp only [β]; ring
  rw [e, integral_affine (fun t => (t - β) * gc' ξ t) (by positivity) β]
  have hint : ∫ t, (t - β) * gc' ξ t = -ξ := by
    have : (fun t => (t - β) * gc' ξ t) = fun t => t * gc' ξ t - β * gc' ξ t := by
      funext t; ring
    rw [this, integral_sub (integrable_mul_gc' hξ hξ1) ((integrable_gc' hξ hξ1).const_mul β),
      integral_const_mul, integral_gc'_eq hξ hξ1, integral_mul_gc'_eq hξ hξ1]; ring
  rw [hint]
  have : |(ξ / σ)⁻¹| = σ / ξ := by
    rw [inv_div]; exact abs_of_pos (by positivity)
  rw [this]; field_simp

theorem tendsto_gev_atTop (hξ : 0 < ξ) (hσ : 0 < σ) : Tendsto (gev ξ σ μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ξ / σ * x + (1 - ξ * μ / σ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity : 0 < ξ / σ))
  have h := (tendsto_gc_atTop hξ).comp h1
  have h2 := h.const_mul (1 / σ)
  rw [mul_zero] at h2
  exact h2

theorem tendsto_gev_atBot (hξ : 0 < ξ) (hσ : 0 < σ) : Tendsto (gev ξ σ μ) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ξ / σ * x + (1 - ξ * μ / σ)) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (by positivity : 0 < ξ / σ))
  have h := (tendsto_gc_atBot ξ).comp h1
  have h2 := h.const_mul (1 / σ)
  rw [mul_zero] at h2
  exact h2

end Domains.Biology.ShapeConformationalRatio.GevCore
