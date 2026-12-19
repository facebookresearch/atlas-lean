/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.EndpointVelocityDisplacement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory intervalIntegral

-- Jiří Lebl, Basic Analysis I, v6.3, §4.3, Exercise 4.3.7, p. 174. The initial position,
-- initial velocity and constant second derivative determine one quadratic, which realizes them.
example (a b c : ℝ) (f : ℝ → ℝ) :
    (Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ (∀ t, deriv (deriv f) t = a) ∧
      deriv f 0 = b ∧ f 0 = c) ↔ f = fun t => c + b * t + a * t ^ 2 / 2 := by
  constructor
  · rintro ⟨hf, hg, ha, hb, hc⟩
    have hvel (t : ℝ) : deriv f t = b + a * t := by
      have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => (ha s) ▸ (hg s).hasDerivAt) (continuous_const.intervalIntegrable _ _)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hb] at h
      linarith
    funext t
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => (hvel s) ▸ (hf s).hasDerivAt)
      ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
    have hi : IntervalIntegrable (fun x : ℝ => a * x) volume 0 t :=
      (continuous_const.mul continuous_id').intervalIntegrable _ _
    change (∫ x in (0 : ℝ)..t, b + a * x) = f t - f 0 at h
    rw [integral_add (continuous_const.intervalIntegrable _ _) hi, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul, hc] at h
    linarith
  · rintro rfl
    have h (t : ℝ) : HasDerivAt (fun t : ℝ => c + b * t + a * t ^ 2 / 2) (b + a * t) t := by
      convert ((hasDerivAt_const t c).add ((hasDerivAt_id' t).const_mul b)).add
        (((hasDerivAt_pow 2 t).const_mul a).div_const 2) using 1
      simp; ring
    have hd : deriv (fun t : ℝ => c + b * t + a * t ^ 2 / 2) = fun t => b + a * t :=
      funext fun t => (h t).deriv
    rw [hd]
    have hv (t : ℝ) : HasDerivAt (fun t : ℝ => b + a * t) a t := by
      simpa using ((hasDerivAt_id' t).const_mul a).const_add b
    exact ⟨fun t => (h t).differentiableAt, fun t => (hv t).differentiableAt,
      fun t => (hv t).deriv, by simp, by simp⟩

-- Unequal endpoint velocities leave exactly [1/4,7/4] for the displacement, endpoints included.
example (D : ℝ) : (∃ x : ℝ → ℝ, Differentiable ℝ x ∧ LipschitzWith 1 (deriv x) ∧
    x 0 = 0 ∧ x 2 = D ∧ deriv x 0 = 0 ∧ deriv x 2 = 1) ↔ D ∈ Icc (1 / 4) (7 / 4) := by
  rw [Real.exists_motion_endpoint_velocity_iff (by norm_num) (by norm_num)]
  norm_num [abs_le, mem_Icc]; grind

-- At full allowed velocity change the interval collapses to a point.
example (D : ℝ) : (∃ x : ℝ → ℝ, Differentiable ℝ x ∧ LipschitzWith 2 (deriv x) ∧
    x 0 = 0 ∧ x 3 = D ∧ deriv x 0 = 1 ∧ deriv x 3 = 7) ↔ D = 12 := by
  rw [Real.exists_motion_endpoint_velocity_iff (by norm_num) (by norm_num)]
  norm_num [abs_le]; constructor <;> intro h <;> grind
