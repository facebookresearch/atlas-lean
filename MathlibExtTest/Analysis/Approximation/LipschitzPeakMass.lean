/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.LipschitzPeakMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory MathlibExt.PeakMass
open scoped Topology NNReal

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.8, p. 243: uniform convergence to
-- zero on [0,1] forces the absolute integrals to vanish. No common Lipschitz bound is needed.
example {f : ℕ → ℝ → ℝ} (h : TendstoUniformlyOn f 0 atTop (Icc 0 1)) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, |f n t|) atTop (𝓝 0) := by
  apply TendstoUniformlyOn.tendsto_intervalIntegral_nhds_zero
  rw [uIcc_of_le zero_le_one]
  change TendstoUniformlyOn (fun n x ↦ |f n x|) (fun _ ↦ 0) atTop (Icc 0 1)
  simpa [Function.comp_def, Real.norm_eq_abs] using uniformContinuous_norm.comp_tendstoUniformlyOn h

-- In the triangular regime, slope four and an absolute height of two force mass at least 1/2.
example {f : ℝ → ℝ} (hf : LipschitzOnWith 4 f (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hp : 2 ≤ |f x|) : 1/2 ≤ ∫ t in (0 : ℝ)..1, |f t| := by
  have H := (isLeast_mass_of_lipschitz_peak 4 (H := 2) (by norm_num)).2
    (show (∫ t in (0 : ℝ)..1, |f t|) ∈ _ from ⟨f, hf, ⟨x, hx, hp⟩, rfl⟩)
  norm_num at H ⊢; exact H

-- The trapezoidal minimum is attained: height four, slope two, mass exactly three.
example : ∃ f : ℝ → ℝ, LipschitzOnWith 2 f (Icc 0 1) ∧ (∃ x ∈ Icc (0 : ℝ) 1, 4 ≤ |f x|) ∧
    (∫ t in (0 : ℝ)..1, |f t|) = 3 := by
  have H := (isLeast_mass_of_lipschitz_peak 2 (H := 4) (by norm_num)).1
  norm_num at H; exact H

-- A zero Lipschitz budget permits constants; the greatest peak equals the mass budget.
example : ∃ f : ℝ → ℝ, LipschitzOnWith 0 f (Icc 0 1) ∧ (∫ t in (0 : ℝ)..1, |f t|) ≤ 7 ∧
    ∃ x ∈ Icc (0 : ℝ) 1, |f x| = 7 := by
  have H := (isGreatest_peak_of_mass_budget 0 (A := 7) (by norm_num)).1
  norm_num at H ⊢; exact H

-- At the transition, an absolute integral at most two and slope four cap every peak at four.
example {f : ℝ → ℝ} (hf : LipschitzOnWith 4 f (Icc 0 1)) (hm : (∫ t in (0 : ℝ)..1, |f t|) ≤ 2)
    (x : ℝ) (hx : x ∈ Icc 0 1) : |f x| ≤ 4 := by
  have H := (isGreatest_peak_of_mass_budget 4 (A := 2) (by norm_num)).2
    (show |f x| ∈ _ from ⟨f, hf, hm, x, hx, rfl⟩)
  norm_num at H ⊢; exact H

-- A common slope bound turns a vanishing mass budget into uniform convergence.
example (A : ℕ → ℝ≥0) (hA : Tendsto (fun n ↦ (A n : ℝ)) atTop (𝓝 0))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, LipschitzOnWith 1 (f n) (Icc 0 1))
    (hm : ∀ n, (∫ t in (0 : ℝ)..1, |f n t|) ≤ A n) : TendstoUniformlyOn f 0 atTop (Icc 0 1) := by
  apply (uniform_decay_iff_mass_and_slope_product (fun _ ↦ 1) A).mpr _ f hf hm
  exact ⟨hA, by simpa using hA⟩

-- Reciprocal mass budgets alone do not force uniform decay when slopes grow linearly.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n : ℕ, LipschitzOnWith (n + 1 : ℝ≥0) (f n) (Icc 0 1)) ∧
    (∀ n, (∫ t in (0 : ℝ)..1, |f n t|) ≤ 1 / ((n : ℝ) + 1)) ∧
    ¬TendstoUniformlyOn f 0 atTop (Icc 0 1) := by
  by_contra! allf
  let K (n : ℕ) : ℝ≥0 := n + 1
  let A (n : ℕ) : ℝ≥0 := 1 / (n + 1)
  have h := ((uniform_decay_iff_mass_and_slope_product K A).mp (by
    simpa [K, A] using allf)).2
  have e (n : ℕ) : (K n : ℝ) * (A n : ℝ) = 1 := by
    change ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1
    field_simp
  simp_rw [e] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
