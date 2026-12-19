/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.EquatorialAntipodes
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Tactic

open EquatorialAntipodes Metric

-- Equality with the antipode detects exactly the equator, not the entire sphere.
example (d : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    project d x = project d (-x) ↔ height d x = 0 := by
  rw [project_eq]; constructor
  · rintro (eq | ⟨h, _⟩)
    · exact (ne_neg_of_mem_unit_sphere ℝ x eq).elim
    · exact h
  · intro h; exact Or.inr ⟨h, rfl⟩
