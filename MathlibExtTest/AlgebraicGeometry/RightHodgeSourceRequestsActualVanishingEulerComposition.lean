/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Tests for the vanishing Euler composition

The polynomial checks test the sign and order of the Weyl calculation at the
constant and linear polynomials. The section check follows the two successive
lifts through the graded maps without using the composition theorem.
-/

namespace MathlibExtTest.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RightDifferentialModules
open MathlibExt.AlgebraicGeometry.RightCoordinateDifferentials
open MathlibExt.AlgebraicGeometry.RightVFiltrationModels
open Polynomial

-- The `-1` cancels the contribution of `∂t` on the constant polynomial.
example : derivative (X * (1 : ℚ[X])) - 1 = 0 ∧ X * derivative (1 : ℚ[X]) = 0 := by
  simp

-- Both expressions give the nonzero result `X` on the linear polynomial.
example : derivative ((X : ℚ[X]) * X) - X = X ∧
    (X : ℚ[X]) * derivative X = X := by
  simp [derivative_mul]

variable (k : Type) [CommRing k] [Algebra ℚ k] (M : Type) [TopologicalSpace M]
  (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k)
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (C : CoordinateDerivation k M O) (N : RightModule k M O)
  (V : RationalVFiltration k M O C N)

-- The raw graded coordinate and derivative send a projected lift to the
-- projection of the section obtained by first acting by `t`, then by `∂`.
example (A : GradedVOperators k M O C N V) (W : Opens M)
    (s : (V.term (-1)).toSheafOfModules.val.obj (op W))
    (t : (V.term (-1 + 1)).toSheafOfModules.val.obj (op W))
    (u : (V.term (-1 + 1 - 1)).toSheafOfModules.val.obj (op W))
    (ht : ((V.term (-1 + 1)).ι.val.app (op W)).hom t =
      rightCoordinate k M O C N W (((V.term (-1)).ι.val.app (op W)).hom s))
    (hu : ((V.term (-1 + 1 - 1)).ι.val.app (op W)).hom u =
      rightPartial k M O C N W (((V.term (-1 + 1)).ι.val.app (op W)).hom t)) :
    (((A.coordinateMap (-1) ≫ A.partialMap (-1 + 1)).val.app (op W)).hom)
        (((gradedProjection k M O C N V (-1)).val.app (op W)).hom s) =
      ((gradedProjection k M O C N V (-1 + 1 - 1)).val.app (op W)).hom u := by
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply, A.coordinate_normal (-1) W s t ht, A.partial_normal (-1 + 1) W t u hu]

-- A client can use the theorem as an equality of the underlying sheaf maps.
example (A : GradedVOperators k M O C N V) :
    (vanishingNilpotent k M O C N V A).asHom = (A.eulerMap (-1)).asHom := by
  rw [MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition.actual_vanishing_euler_composition]

end MathlibExtTest.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition
