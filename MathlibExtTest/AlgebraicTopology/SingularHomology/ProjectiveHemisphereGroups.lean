/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.ProjectiveHemisphereGroups
import Mathlib.Tactic

open EquatorialAntipodes AlgebraicTopology CategoryTheory CategoryTheory.Limits ZeroObject
open scoped LinearAlgebra.Projectivization

-- The projective hemisphere alone lacks the two-sphere's top class, whereas the
-- three-dimensional projective hemisphere already has one integral top class.
example : IsZero (singularHomologyℤ 2 (TopCat.of (ℙ ℝ (Fin 3 → ℝ)))) ∧
    Nonempty (singularHomologyℤ 3 (TopCat.of (ℙ ℝ (Fin 4 → ℝ))) ≅ AddCommGrpCat.of ℤ) := by
  have e : singularHomologyℤ 2 (TopCat.of (ℙ ℝ (Fin 3 → ℝ))) ≅ 0 := by simpa using plane_groups 2
  exact ⟨(isZero_zero _).of_iso e, ⟨by simpa using three_groups 3⟩⟩
