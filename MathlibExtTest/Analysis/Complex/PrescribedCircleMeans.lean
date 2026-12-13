/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PrescribedCircleMeans
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Complex Set Metric intervalIntegral MathlibExt.CirclePathMean

-- Half an extra period can be traversed without changing any continuous scalar periodic average.
example : ∃ T : ℝ → ℝ, Continuous T ∧ StrictMono T ∧ T 0 = 0 ∧ T 1 = 3/2 ∧
    ∀ H : ℝ → ℝ, Continuous H → Function.Periodic H 1 →
      (∫ t in (0 : ℝ)..1, H (T t)) = ∫ t in (0 : ℝ)..1, H t := by
  convert exists_period_preserving_clock (E := ℝ) (d := 1/2) (by constructor <;> norm_num) using 1
  norm_num

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.9, p. 143 asks for a nonvanishing
-- continuous curve of mean zero. Here the endpoints are antipodal, and all positive moments
-- vanish for the same curve; only the first moment is requested in the exercise.
example : ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = 1 ∧ g 1 = -1 ∧ (∀ t, g t ≠ 0) ∧
    (∫ t in (0 : ℝ)..1, g t) = 0 ∧ ∀ n : ℕ, 0 < n → (∫ t in (0 : ℝ)..1, (g t)^n) = 0 := by
  obtain ⟨g, hg, h0, h1, hn, rep⟩ := exists_representing_path (a := 0) (u := 1) (v := -1)
    (by simp) (by simp) (by simp)
  refine ⟨g, hg, h0, h1, fun t h ↦ ?_, rep id differentiable_id.diffContOnCl, fun n hp ↦ ?_⟩
  · simpa [h] using hn t
  · simpa only [zero_pow hp.ne'] using rep (fun z ↦ z^n) (differentiable_pow n).diffContOnCl

-- An off-centre point and two unequal endpoints: the exponential and the square have their
-- prescribed integrals simultaneously, not merely along separately chosen paths.
example : ∃ g : ℝ → ℂ, g 0 = I ∧ g 1 = 1 ∧ (∫ t in (0 : ℝ)..1, Complex.exp (g t)) =
    Complex.exp (I/2) ∧ (∫ t in (0 : ℝ)..1, (g t)^2) = (I/2)^2 := by
  obtain ⟨g, _, s, e, _, rep⟩ := exists_representing_path (a := I/2) (u := I) (v := 1)
    (by norm_num [norm_div]) norm_I norm_one
  exact ⟨g, s, e, rep _ Complex.differentiable_exp.diffContOnCl,
    rep _ (differentiable_pow 2).diffContOnCl⟩

-- The common endpoint is an attainable boundary mean even though it is not an interior point.
example : ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = I ∧ g 1 = I ∧ (∀ t, ‖g t‖ = 1) ∧
    (∫ t in (0 : ℝ)..1, g t) = I :=
  (attainable_mean_iff norm_I norm_I).mpr (Or.inr ⟨rfl, rfl⟩)

-- Prescribing endpoints +1 and −1 rules out mean +1.
example : ¬ ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = 1 ∧ g 1 = -1 ∧ (∀ t, ‖g t‖ = 1) ∧
    (∫ t in (0 : ℝ)..1, g t) = 1 := by
  intro h; have H := (attainable_mean_iff (u := 1) (v := -1) (by simp) (by simp)).mp h
  norm_num at H

-- Outside the disc no unit-circle path attains the prescribed mean.
example {a : ℂ} (ha : 1 < ‖a‖) : ¬ ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = 1 ∧ g 1 = 1 ∧
    (∀ t, ‖g t‖ = 1) ∧ (∫ t in (0 : ℝ)..1, g t) = a := by
  intro h; rcases (attainable_mean_iff norm_one norm_one).mp h with hi | ⟨e, _⟩
  · exact ha.asymm hi
  · simp [← e] at ha
