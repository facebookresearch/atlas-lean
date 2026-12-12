/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.LimitInterchangeCounterexamples

open Filter Set Topology

-- A uniform limit of differentiable functions need not be differentiable at the origin.
example : ¬ ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, Differentiable ℝ (f n)) →
    TendstoUniformlyOn f g atTop (Icc (-1) 1) → DifferentiableAt ℝ g 0 := by
  intro h
  obtain ⟨f, g, hf, hu, hg⟩ := Real.exists_differentiable_tendstoUniformlyOn_not_differentiableAt
  exact hg (h f g hf hu)

-- The derivatives at `1` are eventually close to `1`, unlike the derivative `0` of the limit.
example : ∀ᶠ n : ℕ in atTop, 1 / 2 < deriv (fun x : ℝ ↦ x ^ n / n) 1 :=
  Real.tendstoUniformlyOn_pow_div_and_tendsto_deriv.2.1.eventually (lt_mem_nhds (by norm_num))

-- The textbook's true/false statement about everywhere discontinuous functions is false.
example : ¬ ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ¬ ContinuousWithinAt (f n) (Icc 0 1) x) →
    TendstoUniformlyOn f g atTop (Icc 0 1) →
    ∀ x ∈ Icc (0 : ℝ) 1, ¬ ContinuousWithinAt g (Icc 0 1) x := by
  intro h
  obtain ⟨f, g, hf, hu, hg⟩ := Real.exists_nowhere_continuous_tendstoUniformlyOn_continuous
  exact h f g hf hu 0 (left_mem_Icc.mpr zero_le_one) (hg 0 (left_mem_Icc.mpr zero_le_one))

-- Pointwise convergence to zero does not even keep the `L¹` norms bounded.
example : ∃ f : ℕ → ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
    ∀ᶠ n in atTop, 100 ≤ ∫ x in (0 : ℝ)..1, |f n x| := by
  obtain ⟨f, -, hp, hi⟩ := Real.exists_tendsto_zero_integral_abs_tendsto_atTop
  exact ⟨f, hp, hi.eventually_ge_atTop 100⟩

-- The alternating example starts with integral `-1` and then `1`.
example : ∃ f : ℕ → ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
    ∫ x in (0 : ℝ)..1, f 0 x = -1 ∧ ∫ x in (0 : ℝ)..1, f 1 x = 1 := by
  obtain ⟨-, f, -, hp, hi⟩ := Real.exists_tendsto_zero_integrals_unbounded_and_alternating
  exact ⟨f, hp, by simpa using hi 0, by simpa using hi 1⟩

-- The increasing example: the integrals exceed any bound.
example : ∃ f : ℕ → ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
    ∫ x in (0 : ℝ)..1, f 0 x < ∫ x in (0 : ℝ)..1, f 1 x := by
  obtain ⟨⟨f, -, hp, hmono, -⟩, -⟩ := Real.exists_tendsto_zero_integrals_unbounded_and_alternating
  exact ⟨f, hp, hmono zero_lt_one⟩

-- Uniformly small functions whose improper integrals all equal one: the limits differ.
example : ∃ f : ℕ → ℝ → ℝ, TendstoUniformly f 0 atTop ∧
    ∀ n, Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f n x) (atBot ×ˢ atTop) (𝓝 1) := by
  obtain ⟨f, -, hu, hi⟩ := Real.exists_tendstoUniformly_zero_improper_integral_one
  exact ⟨f, hu, hi⟩
