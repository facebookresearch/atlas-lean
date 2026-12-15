/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleQuotientCoefficientObstruction
public import MathlibExtTest.Algebra.Homology.SequentialSnakeNonflatTensorTests
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Nonflat tensor coefficients of decreasing cochain diagrams

Extension of scalars from integers to ZMod2 supplies the native adjunction
unit. Forgetting its source and restricted target to abelian groups gives an
additive coefficient transformation. Original integer one reaches the same
nonzero tensor unit, while original integer two is killed.

For an arbitrary decreasing cochain diagram, the native prolongation of this
unit acts on the original adjacent quotient projection and its positive Roos
obstruction. No preservation of kernels or exactness of tensor extension is
required for these coefficient squares.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.DecreasingDiagram CochainComplex.DecreasingDiagram.AdjacentQuotient
open scoped TensorProduct ChangeOfRings

namespace MathlibExtTest.NearCycleNonflatCoefficientTests

local notation "H" => MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients.H
local notation "f" => MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients.scalarRingHom
local notation "Z" => CategoryTheory.ShortComplex.IntegerQuotient.Z

/-- The original integral coefficients are forgotten only to abelian groups. -/
def integralCoefficients : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}

/-- The same native tensor extension is restricted and then forgotten to abelian groups. -/
def nonflatCoefficients : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  (H ⋙ ModuleCat.restrictScalars f) ⋙ integralCoefficients

instance integralCoefficients_additive : integralCoefficients.Additive := by
  change (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).Additive
  infer_instance

instance nonflatCoefficients_additive : nonflatCoefficients.Additive := by
  letI : H.Additive := MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients.tensor_additive
  change ((H ⋙ ModuleCat.restrictScalars f) ⋙ integralCoefficients).Additive
  infer_instance

/-- The actual extension/restriction unit gives the coefficient transformation. -/
def tensorUnitCoefficient : integralCoefficients ⟶ nonflatCoefficients :=
  Functor.whiskerRight (ModuleCat.extendRestrictScalarsAdj f).unit integralCoefficients

/-- Every component is the native tensor unit map on the original module element. -/
theorem tensorUnitCoefficient_apply (X : ModuleCat.{0} ℤ) (x : X) :
    tensorUnitCoefficient.app X x = (1 : ZMod 2) ⊗ₜ[ℤ,f] x :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply f X x

/-- Original integer one reaches the native tensor unit. -/
theorem tensorUnitCoefficient_one :
    tensorUnitCoefficient.app Z (1 : ℤ) = SequentialSnakeNonflatTensor.unit :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply f Z (1 : ℤ)

/-- This unit is nonzero before taking any kernel or quotient. -/
theorem tensorUnitCoefficient_one_nonzero : tensorUnitCoefficient.app Z (1 : ℤ) ≠ 0 := by
  simpa only [tensorUnitCoefficient_one] using SequentialSnakeNonflatTensor.unit_nonzero

/-- Naturality retains the original scalar-two input and the original tensor killing law. -/
theorem tensorUnitCoefficient_scalar_two_killed :
    tensorUnitCoefficient.app Z
      ((CategoryTheory.ShortComplex.IntegerQuotient.scalar 2).hom (1 : ℤ)) = 0 := by
  have h := congrArg (fun t : integralCoefficients.obj Z ⟶ nonflatCoefficients.obj Z =>
      t (1 : ℤ))
    (tensorUnitCoefficient.naturality (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2))
  change tensorUnitCoefficient.app Z
      ((CategoryTheory.ShortComplex.IntegerQuotient.scalar 2).hom (1 : ℤ)) =
    (H.map (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2)).hom
      (tensorUnitCoefficient.app Z (1 : ℤ)) at h
  rw [tensorUnitCoefficient_one, SequentialSnakeNonflatTensor.scalar_two_kills_unit] at h
  exact h

/-- The actual original input two is killed by the unit coefficient. -/
theorem tensorUnitCoefficient_two_zero : tensorUnitCoefficient.app Z (2 : ℤ) = 0 := by
  have h := tensorUnitCoefficient_scalar_two_killed
  norm_num [CategoryTheory.ShortComplex.IntegerQuotient.scalar_apply] at h
  exact h

/-- The coefficient is not monic on the original integral module. -/
theorem tensorUnitCoefficient_not_mono : ¬ Mono (tensorUnitCoefficient.app Z) := by
  intro hm
  have hi := (AddCommGrpCat.mono_iff_injective (tensorUnitCoefficient.app Z)).1 hm
  have hz : tensorUnitCoefficient.app Z (2 : ℤ) = tensorUnitCoefficient.app Z (0 : ℤ) := by
    rw [tensorUnitCoefficient_two_zero, map_zero]
  have h := hi hz
  norm_num at h

variable (X : ℤᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ)

local notation "DF" => X ⋙ integralCoefficients.mapHomologicalComplex (.up ℤ)
local notation "DG" => X ⋙ nonflatCoefficients.mapHomologicalComplex (.up ℤ)

/-- The native cochain prolongation of the same nonmonic unit acts on the
original decreasing diagram at every integer cutoff. -/
abbrev tensorDiagramCoefficient : DF ⟶ DG :=
  Functor.whiskerLeft X (NatTrans.mapHomologicalComplex tensorUnitCoefficient (.up ℤ))

-- The original natural cokernel projection is retained by the tensor unit.
example (p n : ℤ) :
    cokernel.π (towerAdjacentMap DF p n) ≫
        quotientCoefficientMap (tensorDiagramCoefficient X) p n =
      sequentialSuccessorMap (towerCoefficientMap (tensorDiagramCoefficient X) p n) ≫
        cokernel.π (towerAdjacentMap DG p n) :=
  π_quotientCoefficientMap (tensorDiagramCoefficient X) p n

-- The positive Roos square accepts the same nonflat, nonmonic coefficient.
example (p n : ℤ) :
    sequentialEpiObstruction (cokernel.π (towerAdjacentMap DF p n)) ≫
        sequentialLimOneMap (quotientProjectionKernelMap (tensorDiagramCoefficient X) p n) =
      limMap (quotientCoefficientMap (tensorDiagramCoefficient X) p n) ≫
        sequentialEpiObstruction (cokernel.π (towerAdjacentMap DG p n)) :=
  quotient_positiveObstruction_coefficient (tensorDiagramCoefficient X) p n

end MathlibExtTest.NearCycleNonflatCoefficientTests
