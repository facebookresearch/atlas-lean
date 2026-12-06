/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The expected minimum of two independent centered Gaussians

If `G₁`, `G₂` are independent with law `N(0, σ²)`, then `E[min G₁ G₂] = -σ / √π`.

## Main declarations

* `ProbabilityTheory.integral_min_of_indep_gaussianReal`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- For independent `G₁ G₂ ~ N(0, σ²)`, `∫ min (G₁ ω) (G₂ ω) dP = -σ / √π`. -/
theorem integral_min_of_indep_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G₁ G₂ : Ω → ℝ) (σ : ℝ≥0)
    (hG₁ : HasLaw G₁ (gaussianReal 0 (σ ^ 2)) P)
    (hG₂ : HasLaw G₂ (gaussianReal 0 (σ ^ 2)) P)
    (hindep : IndepFun G₁ G₂ P) :
    ∫ ω, min (G₁ ω) (G₂ ω) ∂P = -(σ : ℝ) / Real.sqrt Real.pi := by
  by_cases hσ : σ = 0
  · subst σ
    have hzero1 : G₁ =ᵐ[P] 0 := by
      norm_num [gaussianReal_zero_var] at hG₁
      have hh := hG₁.ae_iff (p := fun x : ℝ => x = 0) (by fun_prop)
      change ∀ᵐ ω ∂P, G₁ ω = 0
      rw [hh]
      simp
    have hzero2 : G₂ =ᵐ[P] 0 := by
      norm_num [gaussianReal_zero_var] at hG₂
      have hh := hG₂.ae_iff (p := fun x : ℝ => x = 0) (by fun_prop)
      change ∀ᵐ ω ∂P, G₂ ω = 0
      rw [hh]
      simp
    have hminzero : (fun ω => min (G₁ ω) (G₂ ω)) =ᵐ[P] (fun _ => (0 : ℝ)) := by
      filter_upwards [hzero1, hzero2] with ω h1 h2
      simp [h1, h2]
    rw [integral_congr_ae hminzero]
    simp
  have hG₂neg : HasLaw (-G₂) (gaussianReal 0 (σ ^ 2)) P := by
    convert gaussianReal_neg hG₂ using 1
    simp
  have hindepneg : IndepFun G₁ (-G₂) P := hindep.neg_right
  have hdiff : HasLaw (G₁ - G₂) (gaussianReal 0 (σ ^ 2 + σ ^ 2)) P := by
    have hadd := hindepneg.hasLaw_add hG₁ hG₂neg
    rw [gaussianReal_conv_gaussianReal] at hadd
    convert hadd using 1
    ext ω
    simp
  have hG₁_int : Integrable G₁ P := by
    have hid : Integrable id (gaussianReal 0 (σ ^ 2)) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal (1 : ℝ≥0))
    have hm := (integrable_map_measure
      (by rw [hG₁.map_eq]; exact hid.aestronglyMeasurable) hG₁.aemeasurable).mp
    exact hm (hG₁.map_eq ▸ hid)
  have hG₂_int : Integrable G₂ P := by
    have hid : Integrable id (gaussianReal 0 (σ ^ 2)) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal (1 : ℝ≥0))
    have hm := (integrable_map_measure
      (by rw [hG₂.map_eq]; exact hid.aestronglyMeasurable) hG₂.aemeasurable).mp
    exact hm (hG₂.map_eq ▸ hid)
  have hdiff_int : Integrable (G₁ - G₂) P := hG₁_int.sub hG₂_int
  have habs_int : Integrable (fun ω => |G₁ ω - G₂ ω|) P := by
    exact hdiff_int.abs
  have hmin : (fun ω => min (G₁ ω) (G₂ ω)) =
      fun ω => (G₁ ω + G₂ ω - |G₁ ω - G₂ ω|) / 2 := by
    funext ω
    rcases le_total (G₁ ω) (G₂ ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [hmin]
  rw [integral_div]
  change (P[(G₁ + G₂) - fun a => |G₁ a - G₂ a|]) / 2 = _
  rw [integral_sub' (hG₁_int.add hG₂_int) habs_int]
  rw [integral_add' hG₁_int hG₂_int]
  have hmean1 : ∫ ω, G₁ ω ∂P = 0 := by
    rw [hG₁.integral_eq]
    exact integral_id_gaussianReal
  have hmean2 : ∫ ω, G₂ ω ∂P = 0 := by
    rw [hG₂.integral_eq]
    exact integral_id_gaussianReal
  have habs : ∫ ω, |G₁ ω - G₂ ω| ∂P = 2 * (σ : ℝ) / √π := by
    rw [show (fun ω => |G₁ ω - G₂ ω|) = abs ∘ (G₁ - G₂) by rfl]
    rw [hdiff.integral_comp (by fun_prop)]
    have hv : σ ^ 2 + σ ^ 2 ≠ 0 := by positivity
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul]
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    rw [show (fun x : ℝ => (√(2 * π * (↑(σ ^ 2 + σ ^ 2) : ℝ)))⁻¹ *
        rexp (-x ^ 2 / (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))) * |x|) =
        fun x : ℝ => (√(2 * π * (↑(σ ^ 2 + σ ^ 2) : ℝ)))⁻¹ *
          ((fun y : ℝ => rexp (-y ^ 2 / (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))) * y) |x|) by
      funext x
      rw [← sq_abs]
      ring]
    rw [integral_const_mul, integral_comp_abs (f := fun y : ℝ =>
      rexp (-y ^ 2 / (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))) * y)]
    have hb : (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))⁻¹ > 0 := by positivity
    have hi := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (1 : ℝ))
      (b := (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))⁻¹) (by norm_num) (by norm_num) hb
    norm_num [Real.rpow_neg_one] at hi
    have hi' : (∫ x : ℝ in Ioi 0,
        rexp (-x ^ 2 / (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))) * x) =
        (↑(σ ^ 2 + σ ^ 2) : ℝ) := by
      rw [show (fun x : ℝ => rexp (-x ^ 2 / (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ))) * x) =
          fun x : ℝ => x * rexp (-((↑σ ^ 2 + ↑σ ^ 2)⁻¹ * (1 / 2) * x ^ 2)) by
        funext x
        rw [show -x ^ 2 / (2 * (↑(σ ^ 2 + σ ^ 2) : ℝ)) =
            -((↑σ ^ 2 + ↑σ ^ 2)⁻¹ * (1 / 2) * x ^ 2) by
          push_cast
          ring]
        ring]
      rw [hi]
      push_cast
      ring
    rw [hi']
    have hsqrt : √(2 * π * (↑(σ ^ 2 + σ ^ 2) : ℝ)) = 2 * (σ : ℝ) * √π := by
      rw [show 2 * π * (↑(σ ^ 2 + σ ^ 2) : ℝ) = (2 * (σ : ℝ) * √π) ^ 2 by
        push_cast
        calc
          _ = 4 * (σ : ℝ) ^ 2 * π := by ring
          _ = (2 * (σ : ℝ) * √π) ^ 2 := by
            have hp : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
            nlinarith]
      rw [Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    field_simp
    push_cast
    ring
  rw [hmean1, hmean2, habs]
  ring

end ProbabilityTheory
