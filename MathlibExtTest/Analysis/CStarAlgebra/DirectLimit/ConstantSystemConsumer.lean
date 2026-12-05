/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Analysis.CStarAlgebra.DirectLimit.Completion
import Mathlib.Tactic.NormNum

/-! A constant directed system of scalar C-star algebras, tested on nonzero stage elements. -/

noncomputable section

namespace MathlibExtTest.DirectLimitConstantSystemConsumer

open CStarAlgebra.DirectLimit

private abbrev scalarSystem : IsometricSystem ℕ where
  Stage _ := ℂ
  stageCStarAlgebra _ := inferInstance
  map _ _ _ := NonUnitalStarAlgHom.id ℂ ℂ
  map_refl _ := rfl
  map_trans := by
    intro i j k hij hjk
    ext z
    rfl
  norm_map := by
    intro i j hij z
    rfl

-- Completed and Raw are reducible carrier aliases; generic instance search does not
-- recover this system from the reduced quotient/completion carrier. Test the public
-- bundled constructor explicitly, before the local instance used by the value tests.
example : NonUnitalCStarAlgebra scalarSystem.Completed :=
  CStarAlgebra.DirectLimit.IsometricSystem.completedCStarAlgebra scalarSystem

local instance instScalarCompletedCStarAlgebra : NonUnitalCStarAlgebra scalarSystem.Completed :=
  CStarAlgebra.DirectLimit.IsometricSystem.completedCStarAlgebra scalarSystem

private def stageMaps : ∀ i : ℕ, scalarSystem.Stage i →⋆ₙₐ[ℂ] ℂ :=
  fun _ => NonUnitalStarAlgHom.id ℂ ℂ

private theorem stageMaps_compatible :
    ∀ {i j : ℕ} (hij : i ≤ j),
      (stageMaps j).comp (scalarSystem.map i j hij) = stageMaps i := by
  intro i j hij
  ext z
  rfl

example :
    scalarSystem.rawLift stageMaps stageMaps_compatible
      (scalarSystem.rawOf 3 (1 + 2 * Complex.I)) = 1 + 2 * Complex.I :=
  scalarSystem.rawLift_rawOf stageMaps stageMaps_compatible 3 (1 + 2 * Complex.I)

example :
    scalarSystem.lift stageMaps stageMaps_compatible
      (scalarSystem.of 5 (1 + 2 * Complex.I)) = 1 + 2 * Complex.I :=
  scalarSystem.lift_of stageMaps stageMaps_compatible 5 (1 + 2 * Complex.I)

example :
    scalarSystem.of 7 (scalarSystem.map 2 7 (by norm_num) Complex.I) =
      scalarSystem.of 2 Complex.I ∧ ‖scalarSystem.of 2 Complex.I‖ = 1 := by
  refine ⟨scalarSystem.of_map (by norm_num) Complex.I, ?_⟩
  rw [scalarSystem.norm_of]
  simp

end MathlibExtTest.DirectLimitConstantSystemConsumer
