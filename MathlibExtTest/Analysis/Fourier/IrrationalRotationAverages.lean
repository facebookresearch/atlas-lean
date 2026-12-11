/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.IrrationalRotationAverages
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Topology Finset

-- Averages of `cos j` over `j = 1, …, n` tend to `0`, since `1 / (2π)` is irrational.
example : Tendsto (fun n : ℕ ↦ (1 / n : ℝ) * ∑ j ∈ Icc 1 n, Real.cos (j * 1)) atTop (𝓝 0) := by
  have hγ : Irrational (1 / (2 * Real.pi)) := by
    have := (irrational_pi.natCast_mul (m := 2) two_ne_zero).inv
    simpa [one_div] using this
  have h := IrrationalRotationAverages.tendsto_average_periodic Real.continuous_cos
    (fun x ↦ Real.cos_add_two_pi x) hγ
  rwa [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero, mul_zero] at h

-- The exercise's literal hypothesis, irrationality of `γ` alone, does not suffice.
example : ¬ ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) → ∀ γ : ℝ,
    Irrational γ → Tendsto (fun n : ℕ ↦ (1 / n : ℝ) * ∑ j ∈ Icc 1 n, f (j * γ)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, f x)) := fun h ↦ by
  obtain ⟨γ, hγ, hnot⟩ := IrrationalRotationAverages.exists_irrational_not_tendsto
  exact hnot (h Real.cos Real.continuous_cos (fun x ↦ Real.cos_add_two_pi x) γ hγ)
