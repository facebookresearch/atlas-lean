/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.CoefficientReindex
import MathlibExt.CategoryTheory.Abelian.Ext.DerivedLinearCoyoneda
import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic

/-!
# A positive-degree comparison after restriction of torsion coefficients

Restrict a lifted `ZMod 3` right module to the integers. The regular principal
quotient by `3` has a Yoneda Ext-one class represented by the coefficient `1`.
Its nonzero value is detected through the actual coefficient cokernel.

The module-valued derived-Hom comparison transports that class to degree one.
Negation of the identity source functor induces a comparison of delta-functors;
pulling it back along the integer restriction sends detector value `1` to `2`.
A nonidentity coefficient map gives two naturality routes of detector value `1`.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.RestrictionComparisonTorsion

private abbrev S := ℤᵐᵒᵖ
private abbrev K := (ZMod 3)ᵐᵒᵖ
private abbrev A := ModuleCat.{1} S
private abbrev W := ModuleCat.{1} K
private abbrev D := ModuleCat.{1} S
private abbrev scalarMap : S →+* K := (Int.castRingHom (ZMod 3)).op
private abbrev restriction : W ⥤ A := ModuleCat.restrictScalars scalarMap
private abbrev X : W := ModuleCat.of K (ULift.{1} K)
private abbrev B : A := restriction.obj X
private instance : Module S B := B.isModule
private abbrev Q : A := ModuleCat.RegularElement.quotient.{0, 1} ℤ 3
private abbrev coefficientOne : B := ULift.up (MulOpposite.op (1 : ZMod 3))

private theorem threeRegular : IsLeftRegular (3 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h

private theorem restrictionExact (Z : ShortComplex W) (hZ : Z.ShortExact) :
    (Z.map restriction).ShortExact := hZ.map_of_exact restriction

private abbrev coefficientGroup : AddCommGrpCat.{1} := AddCommGrpCat.of B
private abbrev action : coefficientGroup ⟶ coefficientGroup :=
  AddCommGrpCat.ofHom (ModuleCat.RegularElement.coefficientRightAction ℤ 3 B)

private lemma action_zero : action = 0 := by
  apply AddCommGrpCat.ext
  intro b
  apply ULift.ext
  change (MulOpposite.op (3 : ZMod 3)) * b.down = 0
  change (0 : K) * b.down = 0
  exact zero_mul _

private lemma residue_condition : action ≫ 𝟙 coefficientGroup = 0 :=
  (congrArg (fun f : coefficientGroup ⟶ coefficientGroup => f ≫ 𝟙 coefficientGroup)
    action_zero).trans zero_comp

private def residue : cokernel action ⟶ coefficientGroup :=
  cokernel.desc action (𝟙 coefficientGroup) residue_condition

private lemma residue_projection (b : B) : residue.hom ((cokernel.π action).hom b) = b :=
  ConcreteCategory.congr_hom (cokernel.π_desc action (𝟙 coefficientGroup) residue_condition) b

private abbrev extClass : Ext.{1} Q B 1 :=
  ModuleCat.RegularElement.quotientExtOneClass.{0, 1} ℤ B 3 threeRegular coefficientOne

private def extDetector : Ext.{1} Q B 1 →+ B :=
  ((ModuleCat.RegularElement.quotientExtOneIso.{0, 1} ℤ B 3 threeRegular).hom ≫ residue).hom

private lemma extDetector_class : extDetector extClass = coefficientOne := by
  have h := ModuleCat.RegularElement.quotientExtOneIso_class.{0, 1}
    ℤ B 3 threeRegular coefficientOne
  exact (congrArg residue.hom h).trans (residue_projection coefficientOne)

private abbrev F : A ⥤ D := (linearCoyoneda S A).obj (Opposite.op Q)
private abbrev T : CohomologicalDeltaFunctor A D := F.rightDerivedDeltaFunctor
private abbrev V : D := (F.rightDerived 1).obj B

private def derivedComparison : F.rightDerived 1 ≅ Abelian.linearExtFunctorObj S Q 1 :=
  Abelian.rightDerivedLinearCoyonedaIsoExtFunctorObj S Q 1

private def classOne : V := (derivedComparison.inv.app B).hom extClass
private def detector : V →+ B :=
  extDetector.comp (derivedComparison.hom.app B).hom.toAddMonoidHom

private lemma detector_class : detector classOne = coefficientOne := by
  have h : (derivedComparison.hom.app B).hom classOne = extClass :=
    ModuleCat.hom_inv_apply (derivedComparison.app B) extClass
  exact (congrArg extDetector h).trans extDetector_class

private lemma class_ne_zero : classOne ≠ 0 := by
  intro h
  have hz : detector classOne = 0 := (congrArg detector h).trans detector.map_zero
  have hv : (1 : ZMod 3) = 0 :=
    congrArg (fun b : B => b.down.unop) (detector_class.symm.trans hz)
  exact one_ne_zero hv

private def negativeIdentity : (𝟭 A) ≅ (𝟭 A) where
  hom := -𝟙 (𝟭 A)
  inv := -𝟙 (𝟭 A)
  hom_inv_id := (Preadditive.neg_comp_neg _ _).trans (Category.id_comp _)
  inv_hom_id := (Preadditive.neg_comp_neg _ _).trans (Category.id_comp _)

private def sourceComparison :=
  CohomologicalDeltaFunctor.precomposeChangeIso (𝟭 A) (𝟭 A)
    CohomologicalDeltaFunctor.precomposeIdentityShortExact
    CohomologicalDeltaFunctor.precomposeIdentityShortExact negativeIdentity T

private def pulledComparison :=
  CohomologicalDeltaFunctor.precomposeComparisonIso restriction restrictionExact
    (𝟭 A) (𝟭 A) CohomologicalDeltaFunctor.precomposeIdentityShortExact
    CohomologicalDeltaFunctor.precomposeIdentityShortExact T T sourceComparison

private def component : V ⟶ V :=
  (CohomologicalDeltaFunctor.Hom.app pulledComparison.hom 1).app X

private lemma component_neg_identity : component = -𝟙 V := by
  have h := CohomologicalDeltaFunctor.precomposeComparisonIso_hom_app_app
    restriction restrictionExact (𝟭 A) (𝟭 A)
    CohomologicalDeltaFunctor.precomposeIdentityShortExact
    CohomologicalDeltaFunctor.precomposeIdentityShortExact T T sourceComparison 1 X
  change component = (F.rightDerived 1).map (-𝟙 B) at h
  exact h.trans ((Functor.map_neg (F.rightDerived 1) (f := 𝟙 B)).trans
    (congrArg (fun f : V ⟶ V => -f) ((F.rightDerived 1).map_id B)))

private lemma component_value : component.hom classOne = -classOne :=
  congrArg (fun f : V ⟶ V => f.hom classOne) component_neg_identity

private lemma detector_component : detector (component.hom classOne) = -coefficientOne :=
  (congrArg detector component_value).trans
    ((detector.map_neg classOne).trans (congrArg (fun b : B => -b) detector_class))

private def coefficientMap : X ⟶ X := -𝟙 X
private def derivedCoefficient : V ⟶ V := (T.T 1).map (restriction.map coefficientMap)

private lemma derivedCoefficient_neg_identity : derivedCoefficient = -𝟙 V := by
  have h : restriction.map coefficientMap = -𝟙 B :=
    (Functor.map_neg restriction (f := 𝟙 X)).trans
      (congrArg (fun f : B ⟶ B => -f) (restriction.map_id X))
  exact (congrArg (fun f : B ⟶ B => (F.rightDerived 1).map f) h).trans
    ((Functor.map_neg (F.rightDerived 1) (f := 𝟙 B)).trans
      (congrArg (fun f : V ⟶ V => -f) ((F.rightDerived 1).map_id B)))

private lemma coefficient_value : derivedCoefficient.hom classOne = -classOne :=
  congrArg (fun f : V ⟶ V => f.hom classOne) derivedCoefficient_neg_identity

private lemma natural_square : derivedCoefficient ≫ component = component ≫ derivedCoefficient :=
  CohomologicalDeltaFunctor.precomposeComparisonIso_hom_naturality
    restriction restrictionExact (𝟭 A) (𝟭 A)
    CohomologicalDeltaFunctor.precomposeIdentityShortExact
    CohomologicalDeltaFunctor.precomposeIdentityShortExact T T sourceComparison 1 coefficientMap

private lemma left_route : detector (component.hom (derivedCoefficient.hom classOne)) =
    coefficientOne := by
  have h : component.hom (derivedCoefficient.hom classOne) = classOne :=
    (congrArg component.hom coefficient_value).trans
      ((component.hom.map_neg classOne).trans
        ((congrArg (fun z : V => -z) component_value).trans (neg_neg classOne)))
  exact (congrArg detector h).trans detector_class

private lemma right_route : detector (derivedCoefficient.hom (component.hom classOne)) =
    coefficientOne :=
  (congrArg (fun f : V ⟶ V => detector (f.hom classOne)) natural_square).symm.trans left_route

example : scalarMap (MulOpposite.op (3 : ℤ)) = 0 := by decide

example : (MulOpposite.op (3 : ℤ) : S) ≠ 0 := by decide

example : (detector classOne).down.unop = (1 : ZMod 3) ∧ classOne ≠ 0 :=
  ⟨congrArg (fun b : B => b.down.unop) detector_class, class_ne_zero⟩

example : (detector (component.hom classOne)).down.unop = (2 : ZMod 3) :=
  (congrArg (fun b : B => b.down.unop) detector_component).trans (by decide)

example : (detector (component.hom classOne)).down.unop ≠
    (detector classOne).down.unop := by
  have h1 := congrArg (fun b : B => b.down.unop) detector_class
  have h2 := (congrArg (fun b : B => b.down.unop) detector_component).trans
    (by decide : (-coefficientOne).down.unop = (2 : ZMod 3))
  exact fun h => (by decide : (2 : ZMod 3) ≠ 1) (h2.symm.trans (h.trans h1))

example : coefficientMap ≠ 𝟙 X := by
  intro h
  have hx := congrArg (fun f : X ⟶ X => (f.hom coefficientOne).down.unop) h
  exact (by decide : (-1 : ZMod 3) ≠ 1) hx

example : detector (component.hom (derivedCoefficient.hom classOne)) = coefficientOne := left_route

example : detector (derivedCoefficient.hom (component.hom classOne)) = coefficientOne := right_route

example : derivedCoefficient ≫ component = component ≫ derivedCoefficient := natural_square

end MathlibExtTest.RestrictionComparisonTorsion
