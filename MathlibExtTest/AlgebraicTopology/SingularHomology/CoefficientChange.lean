/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CoefficientChange
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology

/-!
# Tests for rational coefficients in two categories

Vanishing of sphere homology with coefficients in the abelian group `ℚ` transfers to
coefficients in the rational vector space `ℚ`.
-/

open CategoryTheory Limits AlgebraicTopology

namespace MathlibExtTest.AlgebraicTopology.SingularHomology.CoefficientChange

-- Vanishing of sphere homology transfers from abelian-group to rational coefficients.
example : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.sphere.{0} 2)) :=
  isZero_singularHomology_of_isZero_addCommGrp _ 1
    (isZero_sphereHomology_of_ne _ 2 1 (by decide) (by decide))

-- The chain complex comparison is available for the forgetful functor.
noncomputable example : (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj
    ((forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).obj (ModuleCat.of ℚ ℚ)) ≅
      (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ) ⋙
        (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).mapHomologicalComplex _ :=
  SSet.chainComplexFunctorCompIso _ _

end MathlibExtTest.AlgebraicTopology.SingularHomology.CoefficientChange
