/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.ScalingParameterTheory
import Batteries.Tactic.Lint

/-! Tests of the rank-one frame action on the full affine parameter line. -/

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry PerverseSheaves GeneralLinearFrameSchemes HodgeModuliSchemes
open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

noncomputable section

variable (F : FrameTheory 1)

-- The inverse point dictionary realizes any prescribed unit in the actual matrix entry.
example (S : ComplexScheme) (u : Γ(S.left, ⊤)ˣ) :
    let T := @scalingParameterTheory F
    ((T.units S).symm u).left.appTop.hom (coordinate 1 0 0) = u.val := by
  dsimp only
  rw [(@scalingParameterTheory F).coordinate, Equiv.apply_symm_apply]

-- Scaling by a unit and then its inverse recovers the original parameter section.
example (S : ComplexScheme) (u : Γ(S.left, ⊤)ˣ) (t : S ⟶ parameterLine) :
    let T := @scalingParameterTheory F
    (lift ((T.units S).symm u⁻¹) (lift ((T.units S).symm u) t ≫ T.action.smul) ≫
      T.action.smul).left.appTop.hom parameterCoordinate = t.left.appTop.hom parameterCoordinate := by
  dsimp only
  rw [(@scalingParameterTheory F).multiply, (@scalingParameterTheory F).multiply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp [← mul_assoc]

#print axioms scalingParameterTheory
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.ScalingParameterTheory
