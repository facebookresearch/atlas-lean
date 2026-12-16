/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.ObrienFlemingSpending

@[expose] public section

open ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.ObrienFlemingSpending

/-- The standard normal cdf at its quantile of order `u ∈ (0, 1)` is `u`. -/
private theorem cdf_cdfQuantile_std {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) u) = u :=
  cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu

/-- Two-sided: the function spends nothing at information time `0` and the whole level `α` at
time `1`. -/
example (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (if false then 1 / 2 else 1)) :
    (obrienFlemingSpending false α hα).1 0 = 0 ∧ (obrienFlemingSpending false α hα).1 1 = α := by
  obtain ⟨h0, h1⟩ := (obrienFlemingSpending false α hα).2
  refine ⟨h0, ?_⟩
  have hα' : 0 < α ∧ α < 1 := by simpa using hα
  have hu : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [h1 1 ⟨one_pos, le_rfl⟩]
  simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_one, div_one]
  rw [cdf_cdfQuantile_std hu]
  ring

/-- One-sided: the function spends nothing at information time `0` and the whole level `α` at
time `1`. -/
example (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (if true then 1 / 2 else 1)) :
    (obrienFlemingSpending true α hα).1 0 = 0 ∧ (obrienFlemingSpending true α hα).1 1 = α := by
  obtain ⟨h0, h1⟩ := (obrienFlemingSpending true α hα).2
  refine ⟨h0, ?_⟩
  have hα' : 0 < α ∧ α < 1 / 2 := by simpa using hα
  have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [h1 1 ⟨one_pos, le_rfl⟩]
  simp only [↓reduceIte, Real.sqrt_one, div_one]
  rw [cdf_cdfQuantile_std hu]
  ring

/-- At the level `α = 1 / 20`, two-sided, the function spends `1 / 20` at time `1`. -/
example : (obrienFlemingSpending false (1 / 20) (by norm_num)).1 1 = 1 / 20 := by
  have h := (obrienFlemingSpending false (1 / 20) (by norm_num)).2.2 1 ⟨one_pos, le_rfl⟩
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_one, div_one]
  rw [cdf_cdfQuantile_std ⟨by norm_num, by norm_num⟩]
  norm_num

end MathlibExtTest.Probability.Statistics.MultipleTesting.ObrienFlemingSpending
