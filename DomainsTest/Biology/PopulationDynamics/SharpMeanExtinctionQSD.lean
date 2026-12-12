/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SharpMeanExtinctionQSD

open MeasureTheory Set PopulationDynamics.BirthDeath

-- The identity transition is the zero-rate absorbing chain, not an empty model interface.
example : IsAbsorbedBirthDeathTransition (fun _ => 0) (fun _ => 0) (fun _ n => PMF.pure n) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, by simp, ?_⟩
  intro n j t _
  simp only [zero_mul, add_zero]
  exact hasDerivWithinAt_const _ _ _

-- A law already concentrated at zero is not a quasi-stationary law.
example (P : ℝ → ℕ → PMF ℕ) : ¬ IsExtinctionQSD P (PMF.pure 0) := by
  intro h
  simpa [PMF.toMeasure_pure, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi] using h.1

-- Immediate absorption cannot satisfy the strictly positive survival clause, even when
-- the initial distribution is concentrated on positive populations.
example (ν : PMF ℕ) : ¬ IsExtinctionQSD (fun _ _ => PMF.pure 0) ν := by
  intro h
  have hp := (h.2 1 zero_lt_one).1
  simp [PMF.toMeasure_pure, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi] at hp
