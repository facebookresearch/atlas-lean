/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryCoordinates

/-!
# The actual primitive-subcomplex versus homology counterexample

The native integral pointed dg coalgebra has primitive y,z,e, and x has
the nonzero primitive-equation coordinate y⊗z while dx=e. The e-class
survives homology of the actual primitive kernel with coordinate one,
but its original homology image and its genuine kernel-comparison image
are zero. The native connecting obstruction of the actual epimorphic
image quotient is nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryTests

open PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "K" => PrimitiveBoundaryExample.object
local notation "U" => PrimitiveBoundaryExample.unitComplex

example : g ≫ counit = 𝟙 U := g_counit

example : y ≫ ComonObj.primitiveEquation K g = 0 ∧
    z ≫ ComonObj.primitiveEquation K g = 0 := ⟨y_primitive, z_primitive⟩

example : e ≫ ComonObj.primitiveEquation K g = 0 := e_primitive

example : xVector ≫ K.d 0 1 = eVector := x_d

example : xVector ≫ (ComonObj.primitiveEquation K g).f 0 =
    unitZeroIso.inv ≫ yzCorrection.f 0 := x_primitiveEquation

example : xVector ≫ (ComonObj.primitiveEquation K g).f 0 ≠ 0 ∧
    xVector ≫ (ComonObj.primitiveEquation K g).f 0 ≫ wordTensorCoordinate.f 0 ≫
      unitZeroIso.hom = 𝟙 (𝟙_ MC) := ⟨x_not_primitive, x_primitiveEquation_coordinate⟩

example : eToPrimitives ≫ primitiveι = e := eToPrimitives_ι

example : eToPrimitives ≫ primitiveDetector = 𝟙 degreeOne := eToPrimitives_detector

example : primitiveClass ≠ 0 ∧
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom
      (homologyMap primitiveDetector 1 primitiveClass) = (1 : ℤ) := primitive_e_survives

example : homologyMap primitiveι 1 primitiveClass = 0 ∧
    homologyKernelComparison (ComonObj.primitiveEquation K g) 1 primitiveClass = 0 :=
  primitive_e_dies_in_original

example : ¬ Mono (homologyKernelComparison (ComonObj.primitiveEquation K g) 1) ∧
    ¬ IsIso (homologyKernelComparison (ComonObj.primitiveEquation K g) 1) :=
  ⟨primitiveComparison_not_mono, primitiveComparison_not_isIso⟩

example : equationImage ≫ equationRetraction = 𝟙 (U ⊞ U) := equationImage_retraction

example : Epi equationQuotient := inferInstance

example : quotientClass ≠ 0 ∧ homologyKernelComparison equationQuotient 1 quotientClass = 0 :=
  ⟨quotientClass_ne_zero, quotientClass_comparison_zero⟩

example : KernelConnectingObstruction.connecting equationQuotient 0 1
    (by norm_num [ComplexShape.up_Rel]) ≠ 0 := quotient_connecting_ne_zero

example : (KernelConnectingObstruction.obstructionSequence equationQuotient 0 1
    (by norm_num [ComplexShape.up_Rel])).Exact :=
  KernelConnectingObstruction.obstruction_exact equationQuotient 0 1
    (by norm_num [ComplexShape.up_Rel])

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryTests
