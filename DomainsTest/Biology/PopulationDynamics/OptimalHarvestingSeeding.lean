/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.OptimalHarvestingSeeding
import Mathlib.Tactic.NormNum

/-! # Checks for the bounded harvesting and seeding Hamiltonian -/

open OptimalHarvestingSeeding

-- Asymmetric caps distinguish the two signs; equality chooses inaction at either price.
example : thresholdRate 2 5 3 7 1 = -2 ∧ thresholdRate 2 5 3 7 9 = 5 ∧
    thresholdRate 2 5 3 7 3 = 0 ∧ thresholdRate 2 5 3 7 7 = 0 := by
  norm_num [thresholdRate]

-- The selection is not the only optimum at a tie.
example : controlTerm 3 7 3 (-1) = controlTerm 3 7 3 0 ∧
    controlTerm 3 7 7 4 = controlTerm 3 7 7 0 := by
  norm_num [controlTerm]

-- Both trading directions can occur at once for different species.
example : (∑ i : Fin 2, controlTerm 3 7 (if i = 0 then 1 else 9)
    (thresholdRate 2 5 3 7 (if i = 0 then 1 else 9))) = 14 := by
  norm_num [Fin.sum_univ_two, thresholdRate, controlTerm]

-- For a constant test only the discount and the harvest price survive.
example : hjbResidual (fun _ _ => 0) (fun _ _ _ => 0) 3 (fun _ => 2)
    (fun _ => 5) (fun _ _ => 4) (fun _ _ => 7) (fun _ => 2) (0 : Fin 1 → ℝ) = 2 := by
  norm_num [hjbResidual, Fin.sum_univ_one]

open MeasureTheory
open scoped NNReal

-- A zero seeding cap allows the zero cumulative control, including at the initial time.
example {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m) :
    HasRateCap P F (0 : Fin 2 → ℝ) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, adapted_const F _, Filter.Eventually.of_forall fun _ t => ?_⟩
  refine ⟨⟨le_rfl, le_rfl⟩, fun _ => ?_⟩
  simp
