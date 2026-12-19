/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ReciprocalPhasePrimitive
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open BoxIntegral Set MeasureTheory Filter Real intervalIntegral
open scoped Topology Interval

-- The exercise asks for Riemann integrability, not just Bochner interval integrability.
-- Test the tagged Riemann integral on an arbitrary one-dimensional box with any value at 0.
example (I : Box (Fin 1)) (c : ℝ) :
    BoxIntegral.Integrable I IntegrationParams.Riemann
      (fun x => Function.update (fun t : ℝ => sin t⁻¹) 0 c (x 0))
      (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul := by
  apply BoxIntegral.integrable_of_bounded_and_ae_continuous
  · refine ⟨max |c| 1, fun x _ => ?_⟩
    by_cases hx : x 0 = 0
    · simp [hx, Real.norm_eq_abs]
    · simpa [Function.update_of_ne hx, Real.norm_eq_abs] using
        (abs_sin_le_one (x 0)⁻¹).trans (le_max_right |c| 1)
  · have hn : ∀ᵐ x : Fin 1 → ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    have hx0 : x 0 ≠ 0 := by
      intro h; apply hx; funext i
      change x i = (0 : ℝ)
      simpa only [Subsingleton.elim i 0] using h
    apply ContinuousAt.congr_of_eventuallyEq (continuous_sin.continuousAt.comp
      ((continuous_apply 0).continuousAt.inv₀ hx0))
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hx0] with y hy
    exact Function.update_of_ne hy _ _

-- Changing the point value can break pointwise oddness, but not symmetry of the integral.
example (c r : ℝ) : (∫ t in -r..r, Function.update (fun u : ℝ => sin u⁻¹) 0 c t) = 0 := by
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  have he : (∫ t in -r..r, Function.update (fun u : ℝ => sin u⁻¹) 0 c t) =
      ∫ t in -r..r, sin t⁻¹ := intervalIntegral.integral_congr_ae
    (hn.mono fun t ht _ => Function.update_of_ne ht _ _)
  rw [he]
  have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => sin t⁻¹) (a := -r) (b := r)
  simp only [inv_neg, sin_neg, neg_neg, intervalIntegral.integral_neg] at h
  linarith

-- The slope at the singularity is *not* the assigned integrand value when that value is nonzero.
example : let F := fun x => ∫ t in (0 : ℝ)..x, Function.update (fun u : ℝ => sin u⁻¹) 0 7 t
    HasDerivAt F 0 0 ∧ deriv F 0 ≠ 7 := by
  dsimp only
  have h := Real.hasDerivAt_integral_sin_inv 7 0
  simp only [inv_zero, sin_zero] at h
  exact ⟨h, h.deriv.trans_ne (by norm_num)⟩

-- At reciprocal integer periods the normalized primitive approaches +1. Thus its quadratic
-- scale is genuine, not merely an upper estimate that could always be replaced by little-o.
example (c : ℝ) : let x := fun n : ℕ => (2 * π * ((n : ℝ) + 1))⁻¹
    Tendsto (fun n => (∫ t in (0 : ℝ)..x n, Function.update (fun u : ℝ => sin u⁻¹) 0 c t) /
      (x n) ^ 2) atTop (𝓝 1) := by
  intro x
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hlim : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Tendsto.const_mul_atTop (by positivity : 0 < 2 * π)
      (Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop (R := ℝ)) tendsto_const_nhds))
  apply Metric.tendsto_nhds.mpr; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 4) (by positivity)] with n hn
  have hcos : cos (x n)⁻¹ = 1 := by
    dsimp [x]; rw [inv_inv, mul_comm (2 * π)]
    simpa only [Nat.cast_succ] using cos_nat_mul_two_pi (n + 1)
  have hb := abs_integral_sin_inv_sub_quadratic c (x n)
  rw [hcos, mul_one, abs_of_pos (hx n)] at hb
  rw [Real.dist_eq, sub_zero, abs_of_pos (hx n)] at hn
  rw [Real.dist_eq, div_sub_one (pow_ne_zero _ (hx n).ne'), abs_div, abs_pow, abs_of_pos (hx n)]
  apply (div_lt_iff₀ (sq_pos_of_pos (hx n))).mpr
  have hs : 4 * x n < ε := by linarith
  exact hb.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hs (sq_pos_of_pos (hx n))])
