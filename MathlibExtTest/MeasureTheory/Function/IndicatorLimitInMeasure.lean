/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.IndicatorLimitInMeasure
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

-- With the empty target the symmetric differences are the original sets.
example (μ : Measure ℕ) (S : ℕ → Set ℕ)
    (h : TendstoInMeasure μ (fun n ↦ (S n).indicator (fun _ ↦ (1 : ℝ))) atTop (fun _ ↦ 0)) :
    Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
  have h' := (tendstoInMeasure_indicator_one_iff_symmDiff (μ := μ) (S := S) (T := ∅)).mp
    (by simpa using h)
  simpa [Set.symmDiff_def] using h'

-- A constant singleton sequence has zero symmetric differences and hence converges in measure.
example (μ : Measure ℕ) : TendstoInMeasure μ
    (fun _ : ℕ ↦ ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))) atTop
    (({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))) := by
  apply tendstoInMeasure_indicator_one_iff_symmDiff.mpr
  simp

-- On counting measure a finite-mass representative is an actual finite set, with equality
-- everywhere rather than just almost everywhere.
example (S : ℕ → Set ℕ) (hf : ∀ n, (S n).Finite) (g : ℕ → ℝ)
    (h : TendstoInMeasure Measure.count (fun n ↦ (S n).indicator (fun _ ↦ (1 : ℝ))) atTop g) :
    ∃ A : Set ℕ, A.Finite ∧ g = A.indicator (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨A, _, hA, hg, _⟩ := exists_finite_measure_indicator_limit (fun n ↦ (hf n).measurableSet)
    (fun n ↦ (Measure.count_apply_lt_top.mpr (hf n)).ne) h
  exact ⟨A, Measure.count_apply_lt_top.mp hA.lt_top, funext (Measure.ae_count_iff.mp hg)⟩

-- The strict error-level version rules out any intermediate limit value at a Dirac atom.
example (S : ℕ → Set Bool) (g : Bool → ℝ)
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ Measure.dirac true
      {x | a < |(S n).indicator (fun _ ↦ (1 : ℝ)) x - g x|}) atTop (𝓝 0)) :
    g true = 0 ∨ g true = 1 := by
  obtain ⟨A, _, he⟩ := exists_indicator_of_strict_level_convergence
    (fun _ ↦ MeasurableSet.of_discrete) (fun n ↦ measure_ne_top (Measure.dirac true) (S n))
    Measurable.of_discrete h
  have hval : g true = A.indicator (fun _ ↦ (1 : ℝ)) true := by simpa [EventuallyEq] using he
  by_cases ha : true ∈ A <;> simp [hval, ha]
