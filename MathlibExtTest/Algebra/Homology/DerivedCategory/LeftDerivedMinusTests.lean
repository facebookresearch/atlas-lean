/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusFamily
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Bounded-above reflection, projective computation, and nonidentity counits

The free `ZMod 6` module in degree one reflects to a nonzero term in degree minus one.
Restriction of scalars to `ℤ` computes its left derived value using the native bounded-above
complex API. Its computed degree-one homology has a nonzero class corresponding to coefficient `2`,
and that class is killed by `3`.

Doubling is a nonidentity natural transformation. Its derived transformation satisfies
the native counit equation, and the projective computation isomorphisms are natural
along a parallel-pair parameter family containing doubling and the identity.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD wC wD

namespace LeftDerivedMinusGenericTests

example {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C] :
    (DerivedCategory.Minus.Q C).IsLocalization (CochainComplex.Minus.quasiIso C) :=
  inferInstance

example {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [EnoughProjectives C]
    (F : C ⥤ D) [F.Additive] :
    (DerivedCategory.LeftDerivedMinus.underived F).HasLeftDerivedFunctor
      (CochainComplex.Minus.quasiIso C) :=
  inferInstance

example {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [EnoughProjectives C]
    (F : C ⥤ D) [F.Additive] :
    F.leftDerivedFunctorMinus.IsLeftDerivedFunctor F.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso C) :=
  inferInstance

end LeftDerivedMinusGenericTests

attribute [local instance] HasDerivedCategory.standard

namespace LeftDerivedMinusTests

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} ℤ
private abbrev A := ModuleCat.of R R
private abbrev rawK : CochainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 1).obj A

private def K : CochainComplex.Minus C := ⟨rawK, 1, inferInstance⟩

private instance termProjective (n : ℤ) : Projective (K.obj.X n) := by
  change Projective (((HomologicalComplex.single C (ComplexShape.up ℤ) 1).obj A).X n)
  by_cases hn : n = 1
  · subst n
    rw [HomologicalComplex.single_obj_X_self]
    infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 1 A n hn).projective

private abbrev reflected :=
  unop ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K)

private lemma reflectedTerm : reflected.obj.X (-1) = op A := by
  change op (rawK.X (1 : ℤ)) = op A
  exact congrArg op (HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) (1 : ℤ) A)

example : reflected.obj.IsStrictlyGE (-1) := by
  change CochainComplex.IsStrictlyGE
    ((CochainComplex.opEquivalence C).functor.obj (op rawK)) (-1)
  exact CochainComplex.isStrictlyGE_opEquivalence_obj C rawK 1

example : ¬ IsZero (reflected.obj.X (-1)) := by
  intro h
  rw [reflectedTerm] at h
  have hId := h.unop.eq_of_src (𝟙 A) 0
  have hValue := congrArg (fun f : A ⟶ A => f.hom (2 : R)) hId
  change (2 : R) = 0 at hValue
  exact (by decide : (2 : R) ≠ 0) hValue

private abbrev X := (DerivedCategory.singleFunctor C 1).obj A
private def Xminus : DerivedCategory.Minus C := ⟨X, 1, inferInstance⟩

example : (DerivedCategory.Opposite.reflect C X).IsGE (-1) :=
  (DerivedCategory.Opposite.isLE_iff_reflect_isGE C X 1).1 inferInstance

example :
    (unop ((DerivedCategory.minusOppositeEquivalence C).functor.obj Xminus)).obj =
      DerivedCategory.Opposite.reflect C X := rfl

example :
    (unop ((DerivedCategory.minusOppositeEquivalence C).functor.obj Xminus)).obj.IsGE (-1) := by
  change (DerivedCategory.Opposite.reflect C X).IsGE (-1)
  exact (DerivedCategory.Opposite.isLE_iff_reflect_isGE C X 1).1 inferInstance

private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)

example : (DerivedCategory.Minus.Q C).IsLocalization (CochainComplex.Minus.quasiIso C) :=
  inferInstance

example :
    F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj K) ≅
      (DerivedCategory.Minus.Q D).obj (F.mapCochainComplexMinus.obj K) :=
  F.leftDerivedFunctorMinusObjIso K

private def restrictionTwo : F.obj A := (2 : R)

private abbrev computedCoefficient :=
  (DerivedCategory.homologyFunctor D (1 : ℤ)).obj
    ((DerivedCategory.Minus.ι (C := D)).obj
      (F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj K)))

private def computationCoefficientIso : computedCoefficient ≅ F.obj A :=
  (DerivedCategory.homologyFunctor D (1 : ℤ)).mapIso
      ((DerivedCategory.Minus.ι (C := D)).mapIso (F.leftDerivedFunctorMinusObjIso K)) ≪≫
    (DerivedCategory.homologyFunctorFactors D (1 : ℤ)).app
      (F.mapCochainComplexMinus.obj K).obj ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (1 : ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (1 : ℤ)).app A) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (1 : ℤ) (F.obj A)

private def computedTwo : computedCoefficient := computationCoefficientIso.inv.hom restrictionTwo

private lemma computedTwo_value : computationCoefficientIso.hom.hom computedTwo = restrictionTwo :=
  ModuleCat.hom_inv_apply computationCoefficientIso restrictionTwo

example : computedTwo ≠ 0 := by
  intro h
  have hValue := congrArg computationCoefficientIso.hom.hom h
  rw [computedTwo_value, map_zero] at hValue
  change (2 : R) = 0 at hValue
  exact (by decide : (2 : R) ≠ 0) hValue

example : (3 : ℤ) • computedTwo = 0 := by
  change (3 : ℤ) • computationCoefficientIso.inv.hom restrictionTwo = 0
  have hR : (3 : ℤ) • restrictionTwo = 0 := by
    change (3 : ℤ) • (2 : R) = 0
    decide
  rw [← map_zsmul, hR, map_zero]

private def doubling : F ⟶ F := (2 : ℤ) • 𝟙 F

private lemma doubling_apply : (doubling.app A).hom (1 : R) = (2 : R) := by
  change (2 : ℤ) • (1 : R) = (2 : R)
  decide

example : doubling.app A ≠ 𝟙 (F.obj A) := by
  intro h
  have hValue := congrArg (fun f : F.obj A ⟶ F.obj A => f.hom (1 : R)) h
  rw [doubling_apply] at hValue
  change (2 : R) = 1 at hValue
  exact (by decide : (2 : R) ≠ 1) hValue

example :
    Functor.whiskerLeft (DerivedCategory.Minus.Q C) doubling.leftDerivedFunctorMinus ≫
        F.leftDerivedFunctorMinusCounit =
      F.leftDerivedFunctorMinusCounit ≫ DerivedCategory.LeftDerivedMinus.underivedMap doubling :=
  Functor.leftDerivedNatTrans_fac _ _ _ _ _
    (DerivedCategory.LeftDerivedMinus.underivedMap doubling)

example :
    doubling.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj K) ≫
        F.leftDerivedFunctorMinusCounit.app K =
      F.leftDerivedFunctorMinusCounit.app K ≫
        (DerivedCategory.LeftDerivedMinus.underivedMap doubling).app K :=
  Functor.leftDerivedNatTrans_app _ _ _ _ _
    (DerivedCategory.LeftDerivedMinus.underivedMap doubling) K

private abbrev family : WalkingParallelPair ⥤ (C ⥤ D) := parallelPair doubling (𝟙 F)

private instance familyAdditive (i : WalkingParallelPair) : (family.obj i).Additive := by
  cases i <;> change F.Additive <;> infer_instance

example :
    ((DerivedCategory.LeftDerivedMinusFamily.derived family).map WalkingParallelPairHom.left).app
        ((DerivedCategory.Minus.Q C).obj K) ≫
        (DerivedCategory.LeftDerivedMinusFamily.computationIso family K).hom.app .one =
      (DerivedCategory.LeftDerivedMinusFamily.computationIso family K).hom.app .zero ≫
        ((DerivedCategory.LeftDerivedMinusFamily.underived family).map
          WalkingParallelPairHom.left).app K :=
  (DerivedCategory.LeftDerivedMinusFamily.computationIso family K).hom.naturality
    WalkingParallelPairHom.left

end LeftDerivedMinusTests
