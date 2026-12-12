/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntegerTails

open Set MeasureTheory
open scoped ENNReal NNReal

-- With a single atom of height two, the second threshold counts and the full series sums to two.
example : (∑' n : ℕ, Measure.dirac true {x : Bool | ((n + 1 : ℕ) : ℝ≥0) ≤
    (fun _ ↦ (2 : ℝ≥0)) x}) = 2 := by
  have hlo := (integer_tail_sum_integral_bounds (μ := Measure.dirac true)
    (f := fun _ ↦ (2 : ℝ≥0)) measurable_const).1
  apply le_antisymm (by simpa using hlo)
  calc
    2 = ∑ n ∈ Finset.range 2, Measure.dirac true {x : Bool | ((n + 1 : ℕ) : ℝ≥0) ≤ 2} := by
      norm_num [Finset.sum_range_succ]
    _ ≤ _ := sum_le_tsum _

-- The upper bound holds for every nonnegative function on the two-point space and every measure.
example (f : Bool → ℝ≥0) (μ : Measure Bool) :
    (∫⁻ x, f x ∂μ) ≤ (∑' n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0) ≤ f x}) + μ univ :=
  (integer_tail_sum_integral_bounds (f := f) Measurable.of_discrete).2

-- At a point mass, integrability implies convergence of the real tail series.
example (f : Bool → ℝ) (hn : ∀ x, 0 ≤ f x) :
    Summable (fun n : ℕ ↦ (Measure.dirac false).real {x | (n : ℝ) + 1 ≤ f x}) :=
  (integrable_nonneg_iff_summable_integer_tails Measurable.of_discrete hn).mp
    (integrable_dirac (by simp))

-- Reverse direction under an arbitrary finite measure, including the zero measure.
example (μ : Measure Bool) [IsFiniteMeasure μ] (f : Bool → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hs : Summable (fun n : ℕ ↦ μ.real {x | (n : ℝ) + 1 ≤ f x})) : Integrable f μ :=
  (integrable_nonneg_iff_summable_integer_tails Measurable.of_discrete hn).mpr hs

-- No choice of finite partial sums can detect the constant one-half counterexample.
example : (∑' n : ℕ, Measure.count {x : ℕ | (n : ℝ) + 1 ≤ (fun _ ↦ (1 / 2 : ℝ)) x}) = 0 ∧
    ¬Integrable (fun _ : ℕ ↦ (1 / 2 : ℝ)) Measure.count := by
  obtain ⟨hi, hz⟩ := count_half_not_integrable_zero_integer_tails
  exact ⟨by simp only [hz, tsum_zero], hi⟩
