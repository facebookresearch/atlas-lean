/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.LogGammaPolymer

/-!
# Tests for the log-gamma polymer

## A. Axis laws and small rectangles
-/

open MeasureTheory ProbabilityTheory StatMech.LogGammaPolymer

variable {Ω : Type*} (Y : ℕ × ℕ → Ω → ℝ) (ω : Ω)

example [MeasurableSpace Ω] {P : Measure Ω} {θ μ : ℝ}
    (h : IsStationaryEnvironment P Y θ μ) :
    HasLaw (Y (1, 0)) (invGammaMeasure θ 1) P ∧
    HasLaw (Y (0, 1)) (invGammaMeasure (μ - θ) 1) P := by
  obtain ⟨_, _, _, _, _, laws⟩ := h
  exact ⟨(laws (1, 0) (by decide)).2.2, (laws (0, 1) (by decide)).2.2⟩

example [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ} (h : IsBulkEnvironment P Y μ) :
    HasLaw (Y (1, 1)) (invGammaMeasure μ 1) P :=
  (h.2.2.2 0 0).2.2

example (a : ℕ × ℕ) : partition Y a a ω = 1 := by
  simp [partition, upRightPaths, pathWeight]

example [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (a : ℕ × ℕ) :
    annealedMass Y a a P ∅ = 1 := by
  simp [annealedMass, quenchedMass, partition, upRightPaths, pathWeight]

example : quenchedMass Y (0, 0) (1, 1) ∅ ω = 0 := by
  rw [quenchedMass, ite_eq_right (by decide)]

-- The two orders of the steps share the final weight but not the first one.
example : partition Y (1, 1) (2, 2) ω =
    Y (2, 1) ω * Y (2, 2) ω + Y (1, 2) ω * Y (2, 2) ω := by
  have h : upRightPaths (1, 1) (2, 2) = {{0}, {1}} := by decide
  rw [partition, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [pathWeight, Finset.prod_range_succ]
