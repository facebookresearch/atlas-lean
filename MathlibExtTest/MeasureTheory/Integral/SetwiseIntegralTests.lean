/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.SetwiseIntegralTests
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory Measure Set Filter
open scoped Topology ENNReal NNReal

-- An infinite counting limit is allowed. For the constant test one the liminf is infinite.
example (ν : ℕ → Measure ℕ) (h : ∀ s, MeasurableSet s →
    Tendsto (fun n ↦ ν n s) atTop (𝓝 (count s))) :
    liminf (fun n ↦ ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂ν n) atTop = ∞ := by
  apply top_unique
  simpa [count_univ] using lintegral_le_liminf_of_setwise_tendsto h (fun _ ↦ (1 : ℝ≥0∞))

-- A bounded signed test detects the limiting atom. No topology on the domain is needed.
example (ν : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ s, MeasurableSet s → Tendsto (fun n ↦ ν n s) atTop (𝓝 (dirac true s))) :
    Tendsto (fun n ↦ ∫ b, (if b = true then (-1 : ℝ) else 2) ∂ν n) atTop (𝓝 (-1)) := by
  let f (b : Bool) : ℝ := if b = true then -1 else 2
  have hb : ∀ b, |f b| ≤ 2 := by intro b; cases b <;> norm_num [f]
  simpa [f] using tendsto_integral_bounded_of_setwise h (f := f) Measurable.of_discrete ⟨2, hb⟩

-- An unbounded measurable test has the one-sided moment bound and convergence at each cutoff.
example (ν : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ s, MeasurableSet s → Tendsto (fun n ↦ ν n s) atTop (𝓝 (dirac 3 s))) :
    3 ≤ liminf (fun n ↦ ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν n) atTop ∧
      Tendsto (fun n ↦ ∫ k : ℕ, min (k : ℝ) 2 ∂ν n) atTop (𝓝 2) := by
  obtain ⟨hl, ht⟩ := probability_lintegral_le_liminf_of_setwise h (f := fun k : ℕ ↦ (k : ℝ≥0))
    Measurable.of_discrete
  exact ⟨by simpa using hl, by simpa [min_eq_right (by norm_num : (2 : ℝ) ≤ 3)] using ht 2⟩
