/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.StepPartialSums

open Complex Set Filter
open scoped Real Topology

/-- The step with value `1` at the jump and at `π`. -/
private noncomputable def stepAt : ℝ → ℂ := fun x ↦ if 0 ≤ x then 1 else 0

private lemma stepAt_left : ∀ x ∈ Ioo (-π) 0, stepAt x = 0 := fun x hx ↦ by
  simp [stepAt, not_le.mpr hx.2]

private lemma stepAt_right : ∀ x ∈ Ioo 0 π, stepAt x = 1 := fun x hx ↦ by
  simp [stepAt, hx.1.le]

-- The zeroth partial sum, i.e. the coefficient `c₀`, is already `1 / 2`.
example : ∑ n ∈ Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ), (1 / (2 * π) : ℂ) *
    (∫ x in (-π)..π, stepAt x * Complex.exp (-(n : ℂ) * I * x)) *
    Complex.exp ((n : ℂ) * I * (0 : ℝ)) = 1 / 2 :=
  FourierStepPartialSums.partialSum_step_zero stepAt stepAt_left stepAt_right 0

-- The fifth partial sum, with the value `1` at the jump, is still `1 / 2`, not `φ 0 = 1`.
example : ∑ n ∈ Finset.Icc (-((5 : ℕ) : ℤ)) (5 : ℕ), (1 / (2 * π) : ℂ) *
    (∫ x in (-π)..π, stepAt x * Complex.exp (-(n : ℂ) * I * x)) *
    Complex.exp ((n : ℂ) * I * (0 : ℝ)) = 1 / 2 :=
  FourierStepPartialSums.partialSum_step_zero stepAt stepAt_left stepAt_right 5

-- A genuinely `2π`-periodic step: `1` where `sin x > 0`, else `0`.
private noncomputable def periodicStep : ℝ → ℂ := fun x ↦ if 0 < Real.sin x then 1 else 0

private lemma periodicStep_periodic : Function.Periodic periodicStep (2 * π) := fun x ↦ by
  simp [periodicStep, Real.sin_add_two_pi]

-- The exercise's limit for the periodic step.
example : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (1 / (2 * π) : ℂ) *
    (∫ x in (-π)..π, periodicStep x * Complex.exp (-(n : ℂ) * I * x)) *
    Complex.exp ((n : ℂ) * I * (0 : ℝ))) atTop (𝓝 (1 / 2)) :=
  FourierStepPartialSums.tendsto_partialSum_step_zero periodicStep periodicStep_periodic
    (fun x hx ↦ by
      simp [periodicStep, not_lt.mpr (Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1).le])
    (fun x hx ↦ by simp [periodicStep, Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2])
