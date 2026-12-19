/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Complex.LogCut

/-- The statement at `x = -1`. -/
example : ∃ ε > 0, ∀ δ > 0, ∃ z : ℂ, z ≠ 0 ∧ ‖z - ((-1 : ℝ) : ℂ)‖ < δ ∧
    ε ≤ ‖Complex.log z - Complex.log ((-1 : ℝ) : ℂ)‖ :=
  Complex.exists_pi_le_norm_log_sub_log_of_neg (by norm_num)

/-- Hence the principal logarithm is not continuous at `-1`. -/
example : ¬ ContinuousAt Complex.log ((-1 : ℝ) : ℂ) := by
  intro h
  obtain ⟨ε, hε, H⟩ := Complex.exists_pi_le_norm_log_sub_log_of_neg (x := -1) (by norm_num)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp h ε hε
  obtain ⟨z, -, hz, hz'⟩ := H δ hδ
  have := hd (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at this
  exact absurd this (not_lt.mpr hz')
