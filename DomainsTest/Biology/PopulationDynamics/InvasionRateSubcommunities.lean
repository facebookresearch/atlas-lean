/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.InvasionRateSubcommunities
import Mathlib.Tactic.NormNum

@[expose] public section

open Biology.PopulationDynamics MeasureTheory
open scoped NNReal

-- With no residents the relative boundary is empty, not the whole extinction face.
example {n : ℕ} (Y : Type*) : communityBoundary (n := n) Y ∅ = ∅ := by
  ext z
  simp [communityBoundary]

-- The all-zero state belongs to the relative interior of that face.
example {n : ℕ} {Y : Type*} (y : Y) : ((0 : Fin n → ℝ≥0), y) ∈ communityInterior Y ∅ := by
  simp [communityInterior]

-- Each of two component laws admits a positive-growth species, but their midpoint admits none.
-- This is why checking the extreme points is sufficient for outsiders, not for resident rescue.
private def growth (i z : Bool) : ℝ := if i = z then 1 else -2

example : (∀ z : Bool, ∃ i, 0 < invasionRate growth (Measure.dirac z) i) ∧
    (∀ i, invasionRate growth ((1 / 2 : ℝ≥0) • Measure.dirac false +
      (1 / 2 : ℝ≥0) • Measure.dirac true) i = -(1 / 2 : ℝ)) := by
  constructor
  · intro z
    exact ⟨z, by simp [invasionRate, growth]⟩
  · intro i
    have hf (b : Bool) : Integrable (growth i) (Measure.dirac b) := integrable_dirac (by simp)
    rw [invasionRate, integral_add_measure ((hf false).smul_measure_nnreal)
      ((hf true).smul_measure_nnreal), integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    cases i <;> norm_num [growth, NNReal.smul_def]
