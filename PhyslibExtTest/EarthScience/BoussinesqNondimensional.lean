/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.BoussinesqNondimensional
import Mathlib.Tactic.NormNum

open EarthScience.Boussinesq

private theorem lastCoordinate (z : Fin 4 → ℝ) :
    scaledPoint 2 3 z 3 = (1 / 2 : ℝ) * z 3 := by
  change Fin.cases (3 / 2 ^ 2 : ℝ) (fun _ ↦ 1 / 2) (2 : Fin 3).succ * z 3 = _
  rw [Fin.cases_succ]

-- Depth 2 and diffusivity 3 scale time by 3/4 and every spatial coordinate by 1/2.
example (z : Fin 4 → ℝ) : scaledPoint 2 3 z 0 = 3 / 4 * z 0 ∧
    scaledPoint 2 3 z 3 = 1 / 2 * z 3 := by
  exact ⟨by norm_num [scaledPoint], lastCoordinate z⟩

-- Recover a nonzero dimensional temperature offset and a nonzero temperature gradient.
example (z : Fin 4 → ℝ) : restore 2 3 7 5 (fun y ↦ y 3) z = 7 + 5 * (z 3 / 2) := by
  simp only [restore, lastCoordinate]
  ring

-- The third momentum component has a buoyancy source, even on spatially constant fields.
-- With gravity and thermal expansion 1, choosing a nonzero constant temperature difference
-- rules out a static solution with zero velocity and constant pressure.
example (z : Fin 4 → ℝ) : ¬ EquationsAt 1 1 1 1 1 0 (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 2) z := by
  intro h
  have hv := h.2.1 2
  norm_num [material, laplacian, partialAt] at hv
