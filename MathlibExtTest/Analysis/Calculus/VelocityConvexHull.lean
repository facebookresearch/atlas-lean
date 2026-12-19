/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.VelocityConvexHull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Real VelocityConvexHull

-- Use the complex plane with its Euclidean norm and the real time derivative.
private noncomputable def circle (t : ℝ) : ℂ := sin t • (1 : ℂ) + cos t • Complex.I
private noncomputable def speedVector (t : ℝ) : ℂ := cos t • (1 : ℂ) + (-sin t) • Complex.I

private theorem circle_hd (t : ℝ) : HasDerivAt circle (speedVector t) t :=
  ((hasDerivAt_sin t).smul_const (1 : ℂ)).add ((hasDerivAt_cos t).smul_const Complex.I)

-- Lebl II, Exercise 8.4.4: both coordinates, equal endpoints, derivative, Euclidean speed, and
-- failure of the conclusion that some interior velocity vanishes.
example : (∀ t, (circle t).re = sin t ∧ (circle t).im = cos t) ∧ circle (2 * π) = circle 0 ∧
    (∀ t, deriv circle t = speedVector t ∧ ‖deriv circle t‖ = 1) ∧
    ¬ ∃ t ∈ Ioo 0 (2 * π), deriv circle t = 0 := by
  have hn (t) : ‖speedVector t‖ = 1 := by
    have h := Complex.sq_norm (speedVector t)
    have hh : Complex.normSq (speedVector t) = cos t * cos t + sin t * sin t := by
      simp [Complex.normSq_apply, speedVector, Complex.real_smul, -Complex.ofReal_sin,
        -Complex.ofReal_cos]
    rw [hh] at h; nlinarith [cos_sq_add_sin_sq t, norm_nonneg (speedVector t)]
  refine ⟨fun t => by simp [circle, Complex.real_smul, -Complex.ofReal_sin, -Complex.ofReal_cos],
    by simp [circle],
    fun t => ⟨(circle_hd t).deriv, (circle_hd t).deriv ▸ hn t⟩, ?_⟩
  rintro ⟨t, _, he⟩
  rw [(circle_hd t).deriv] at he; simpa [he] using hn t

-- Nevertheless zero is in the relative interior, and at most three strictly interior times
-- have a positive combination of velocities summing exactly to zero.
example : 0 ∈ intrinsicInterior ℝ (convexHull ℝ (speedVector '' Ioo 0 (2 * π))) ∧
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → ℝ) (w : ι → ℝ), Fintype.card ι ≤ 3 ∧
      (∀ i, t i ∈ Ioo 0 (2 * π)) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • speedVector (t i) = 0 := by
  have hp : 0 < 2 * π := by positivity
  have hc : Continuous circle := continuous_iff_continuousAt.mpr fun t => (circle_hd t).continuousAt
  have hs : slope circle 0 (2 * π) = 0 := by simp [slope_def_module, circle]
  have ht := slope_mem_intrinsicInterior hp hc.continuousOn (fun t _ => circle_hd t)
  obtain ⟨ι, hι, t, w, hn, hi, _, hw, hone, he⟩ :=
    positive_velocity_certificate hp hc.continuousOn (fun t _ => circle_hd t)
  exact ⟨hs ▸ ht, ι, hι, t, w, by simpa using hn, hi, hw, hone, he.trans hs⟩

-- Nonclosed chord in a proper affine hull: (t,t²) on [1,2] has slope (1,3).
example : ((1, 3) : ℝ × ℝ) ∈ intrinsicInterior ℝ
    (convexHull ℝ ((fun t : ℝ => (1, 2 * t)) '' Ioo 1 2)) := by
  let γ (t : ℝ) := (t, t ^ 2)
  have hd (t : ℝ) : HasDerivAt γ (1, 2 * t) t := by
    simpa [γ] using (hasDerivAt_id t).prodMk ((hasDerivAt_id t).pow 2)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h := slope_mem_intrinsicInterior (a := 1) (b := 2) (by norm_num) hc.continuousOn
    (fun t _ => hd t)
  have he : slope γ 1 2 = (1, 3) := by ext <;> norm_num [γ, slope_def_module]
  exact he ▸ h

-- The closure statement does not require finite dimension, even for a closed curve.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ v : ℝ → E} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn γ (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (hba : γ b = γ a) : 0 ∈ closure (convexHull ℝ (v '' Ioo a b)) := by
  simpa [slope_def_module, hba] using slope_mem_closure hab hc hd
