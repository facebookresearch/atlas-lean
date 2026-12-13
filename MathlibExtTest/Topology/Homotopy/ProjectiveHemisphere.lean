/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ProjectiveHemisphere
import Mathlib.Tactic

open EquatorialAntipodes Metric Projectivization

-- Choosing either unit representative of a line on the equator gives the same section value.
example (d : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (hx : x.val.ofLp ≠ 0)
    (eq : height d x = 0) : hemisphere d (mk ℝ x.val.ofLp hx) = project d (-x) ∧
      forgetSide d (project d (-x)) = mk ℝ x.val.ofLp hx := by
  have p := (project_eq d x (-x)).mpr (Or.inr ⟨eq, rfl⟩)
  rw [hemisphere_mk, ite_eq_left eq.ge, ← p]
  exact ⟨rfl, forgetSide_project d x hx⟩
