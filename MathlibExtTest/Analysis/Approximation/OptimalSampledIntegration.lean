/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.OptimalSampledIntegration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

open Set MeasureTheory Metric MathlibExt.SampledIntegration
open scoped NNReal

-- For a point mass at 2 sampled only at 0, unit slope and noise 1 force error at least 3.
example {e : ℝ} (R : (({0} : Set ℝ) → ℝ) → ℝ)
    (h : ∀ (f : ℝ → ℝ) (y : ({0} : Set ℝ) → ℝ), LipschitzWith 1 f →
      (∀ s : ({0} : Set ℝ), |f s - y s| ≤ 1) → |f 2 - R y| ≤ e) : 3 ≤ e := by
  have hi : Integrable (fun t : ℝ ↦ dist t 0) (Measure.dirac 2) := integrable_dirac (by simp)
  have H := (isLeast_sampled_integral_error (Measure.dirac (2 : ℝ)) hi
    (singleton_nonempty 0) 1 (δ := 1) zero_le_one).2 (show e ∈ _ from ⟨R, fun f y hf hy ↦ by
      simpa using h f y hf hy⟩)
  norm_num [infDist_singleton, Real.dist_eq] at H; exact H

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11, p. 233: for a Lipschitz
-- extension the centered average (parametrized on [0,1]) has error at most Kr/2 at radius r.
example {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x : ℝ) (r : ℝ≥0) :
    |(∫ t in (0 : ℝ)..1, f (x + (2 * t - 1) * r)) - f x| ≤ K * r / 2 := by
  let g (t : ℝ) := x + (2 * t - 1) * r
  have hg : LipschitzWith (2 * r) g := by
    apply LipschitzWith.of_dist_le_mul; intro a b
    rw [Real.dist_eq, Real.dist_eq, show g a - g b = (2 * (r : ℝ)) * (a - b) by dsimp [g]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (r : ℝ))]; norm_num
  have H := error_of_single_observation (hf.comp hg).lipschitzOnWith
    (c := 1/2) (δ := 0) (y := f x) (by constructor <;> norm_num) (by simp [g])
  change |(∫ t in (0 : ℝ)..1, f (g t)) - f x| ≤ _
  calc _ ≤ _ := H
       _ = _ := by push_cast; ring

-- At the left endpoint a unit slope costs 1/2, even without noise and for nonlinear estimators.
example (e : ℝ) (R : ℝ → ℝ) (h : ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) →
    |(∫ t in (0 : ℝ)..1, f t) - R (f 0)| ≤ e) : (1 : ℝ) / 2 ≤ e := by
  have H := (isLeast_single_sample 1 (δ := 0) (c := 0) le_rfl (by simp)).2
    (show e ∈ _ from ⟨R, fun f y hf hy ↦ by
      have eq : f 0 = y := sub_eq_zero.mp (abs_nonpos_iff.mp hy)
      simpa only [← eq] using h f hf⟩)
  norm_num at H ⊢; exact H

-- At slope four and noise two, an error budget of three is possible at the midpoint.
example : ∃ R : ℝ → ℝ, ∀ (f : ℝ → ℝ) (y : ℝ), LipschitzOnWith 4 f (Icc 0 1) →
    |f (1/2) - y| ≤ 2 → |(∫ t in (0 : ℝ)..1, f t) - R y| ≤ 3 := by
  have H := (achieves_midpoint_error_iff (K := 4) (by norm_num) (δ := 2) (by norm_num)
    (c := 1/2) (by constructor <;> norm_num)).mpr rfl
  norm_num at H ⊢; exact H

-- The quarter-point cannot meet that same guarantee, even if the estimator is nonlinear.
example : ¬∃ R : ℝ → ℝ, ∀ (f : ℝ → ℝ) (y : ℝ), LipschitzOnWith 4 f (Icc 0 1) →
    |f (1/4) - y| ≤ 2 → |(∫ t in (0 : ℝ)..1, f t) - R y| ≤ 3 := by
  intro h
  have H := (achieves_midpoint_error_iff (K := 4) (by norm_num) (δ := 2) (by norm_num)
    (c := 1/4) (by constructor <;> norm_num)).mp (by norm_num at h ⊢; exact h)
  norm_num at H
