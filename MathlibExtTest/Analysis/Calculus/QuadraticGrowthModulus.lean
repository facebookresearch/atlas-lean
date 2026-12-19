/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.QuadraticGrowthModulus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

open Filter Set Metric MetaMathlibExt QuadraticGrowthModulus
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §8.6, Exercise 8.6.7(c), p. 63, https://www.jirka.org/ra/.
-- Use the coordinate second partials in the determinant condition, not a hypothesis on all rays.
example (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (h0 : fderiv ℝ f 0 = 0)
    (hxx : 0 < hessianMatrix f 0 0 0)
    (hdet : (hessianMatrix f 0 0 1) ^ 2 < hessianMatrix f 0 0 0 * hessianMatrix f 0 1 1) :
    IsStrictLocalMin f 0 ∧ ∃ a > 0, ∃ r > 0, ∀ y ∈ ball 0 r, a * ‖y‖ ^ 2 ≤ f y - f 0 := by
  obtain ⟨hmin, a, ha, h⟩ := planar_test hf h0 hxx (sub_pos.mpr hdet)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨hmin, a, ha, r, hr, fun y hy => by simpa using h (mem_ball.mp hy)⟩

-- The polynomial has growth coefficients approaching one, but the endpoint does not work.
private abbrev cubic (t : ℝ) := t ^ 2 - t ^ 3
private theorem critical : fderiv ℝ cubic 0 = 0 := by
  have h := ((hasDerivAt_pow 2 (0 : ℝ)).sub (hasDerivAt_pow 3 0)).hasFDerivAt.fderiv
  unfold cubic; simpa [Pi.sub_def] using h

private theorem bounds (a : ℝ) :
    (∀ᶠ t in 𝓝 (0 : ℝ), a * ‖t‖ ^ 2 ≤ cubic t) ↔ a < 1 := by
  constructor
  · intro h; obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp h
    have hp : 0 < r / 2 := half_pos hr
    have hdist : dist (r / 2) 0 < r := by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hp] using half_lt_self hr
    have H := hh hdist
    simp only [Real.norm_eq_abs, sq_abs, cubic] at H
    by_contra! he; have hle := mul_le_mul_of_nonneg_right he (sq_nonneg (r / 2))
    nlinarith [pow_pos hp 3]
  · intro ha; apply Metric.eventually_nhds_iff.mpr
    refine ⟨1 - a, sub_pos.mpr ha, ?_⟩; intro t ht
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    have h := mul_le_mul_of_nonneg_right ((le_abs_self t).trans ht.le) (sq_nonneg t)
    simp only [Real.norm_eq_abs, sq_abs, cubic]; nlinarith

example : (∃ u : ℝ, ‖u‖ = 1 ∧ fderiv ℝ (fderiv ℝ cubic) 0 u u = 2) ∧
    IsLUB {a : ℝ | ∀ᶠ t in 𝓝 (0 : ℝ), a * ‖t‖ ^ 2 ≤ cubic t} 1 ∧
    ¬ ∀ᶠ t in 𝓝 (0 : ℝ), (1 : ℝ) * ‖t‖ ^ 2 ≤ cubic t := by
  have hf : ContDiff ℝ 2 cubic := by unfold cubic; fun_prop
  obtain ⟨u, hu, -, hm⟩ := sharp_coefficient (p := 0) hf.contDiffAt
  simp only [critical, zero_apply, sub_zero, cubic, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0)] at hm
  have H : {a : ℝ | ∀ᶠ t in 𝓝 (0 : ℝ), a * ‖t‖ ^ 2 ≤ cubic t} = Iio 1 := by
    ext a; exact bounds a
  change IsLUB {a : ℝ | ∀ᶠ t in 𝓝 (0 : ℝ), a * ‖t‖ ^ 2 ≤ cubic t} _ at hm
  rw [H] at hm ⊢
  have hv : fderiv ℝ (fderiv ℝ cubic) 0 u u / 2 = 1 := hm.unique isLUB_Iio
  exact ⟨⟨u, hu, by linarith⟩, isLUB_Iio, fun h => (lt_irrefl _) ((bounds 1).mp h)⟩

-- Both directions of the criterion: moving the proposed bound all the way to the infimum
-- does not require one radius to work simultaneously for all smaller coefficients.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) {b : ℝ}
    (h : ∀ u : E, ‖u‖ = 1 → 2 * b ≤ fderiv ℝ (fderiv ℝ f) p u u) {a : ℝ} (ha : a < b) :
    ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ f y - f p - fderiv ℝ f p (y - p) :=
  (lower_bounds_iff hf b).mpr (fun u hu => by linarith [h u hu]) a ha

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) {b : ℝ}
    (h : ∀ a < b, ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ f y - f p - fderiv ℝ f p (y - p))
    {u : E} (hu : ‖u‖ = 1) : 2 * b ≤ fderiv ℝ (fderiv ℝ f) p u u := by
  linarith [(lower_bounds_iff hf b).mp h u hu]
