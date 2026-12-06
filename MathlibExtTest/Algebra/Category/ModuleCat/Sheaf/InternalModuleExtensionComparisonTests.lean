/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleExtensionComparison
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! Extend along projection of scalar sheaves on the two-point Sierpiński site. -/

open CategoryTheory Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleExtensionComparisonTests

open InternalRingSheafTests ModuleObj

noncomputable section

attribute [local instance] CommRingObj.ofSheaf

private def pairPresheaf : (Opens space)ᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (U.unop → ℤ × ℤ)
  map {U V} f := CommRingCat.ofHom (RingHom.pi fun x : V.unop ↦
    Pi.evalRingHom (fun _ : U.unop ↦ ℤ × ℤ) ⟨x.1, f.unop.le x.2⟩)
  map_id _ := by ext s x <;> rfl
  map_comp _ _ := by ext s x <;> rfl

private def pairSheaf : Sheaf site CommRingCat :=
  ⟨pairPresheaf, (Presheaf.isSheaf_iff_isSheaf_comp site pairPresheaf (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf space (ℤ × ℤ))⟩

private def projection : pairSheaf ⟶ ringSheaf :=
  ⟨{ app := fun U ↦ CommRingCat.ofHom (RingHom.pi fun x : U.unop ↦
       (RingHom.fst ℤ ℤ).comp (Pi.evalRingHom (fun _ : U.unop ↦ ℤ × ℤ) x))
     naturality := by intros; ext s; rfl }⟩

private abbrev sourceRing := underlyingRingSheaf site pairSheaf
private abbrev targetRing := underlyingRingSheaf site ringSheaf
private abbrev sourceUnit : SheafOfModules.{0} sourceRing := SheafOfModules.unit sourceRing
private abbrev targetUnit : SheafOfModules.{0} targetRing := SheafOfModules.unit targetRing
private abbrev opMap := sameSiteScalarMap site projection
private abbrev E := moduleSheafEquivalence site pairSheaf
private abbrev E' := moduleSheafEquivalence site ringSheaf
private abbrev M := E.inverse.obj sourceUnit
private abbrev N := E'.inverse.obj targetUnit
private instance presheafRight : (PresheafOfModules.pushforward.{0} (F := 𝟭 (Opens space))
    (R := targetRing.obj) (S := sourceRing.obj) opMap.hom).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Opens space))
      (R := targetRing.obj) (S := sourceRing.obj) opMap.hom)

private instance :
    (SheafOfModules.pushforward.{0} (F := 𝟭 (Opens space)) opMap).IsRightAdjoint := by
  let : (PresheafOfModules.pushforward.{0} (F := 𝟭 (Opens space)) opMap.hom).IsRightAdjoint :=
    presheafRight
  exact (SheafOfModules.PullbackConstruction.adjunction.{0} (F := 𝟭 (Opens space))
    (R := targetRing) (S := sourceRing) opMap).isRightAdjoint

private abbrev L := sheafExtensionOfScalars site projection
private abbrev B :=
  SheafOfModules.restrictScalars.{0} ((underlyingRingSheafFunctor site).map projection)
private abbrev internalL := internalExtensionOfScalars site projection
private abbrev internalB := restrictScalarsOfSheafHom site projection
private abbrev a := sheafExtensionRestrictionAdjunction site projection
private abbrev aInt := internalExtensionRestrictionAdjunction site projection
private abbrev α := moduleSheafEquivalence_extendScalars site projection
private abbrev β := moduleSheafEquivalence_restrictScalars site projection

example : E.functor.map (aInt.unit.app M) ≫ β.hom.app (internalL.obj M) =
    a.unit.app (E.functor.obj M) ≫ B.map (α.hom.app M) :=
  moduleSheafEquivalence_extendScalars_unit site projection M

example : L.map (β.hom.app N) ≫ a.counit.app (E'.functor.obj N) =
    α.hom.app (internalB.obj N) ≫ E'.functor.map (aInt.counit.app N) :=
  moduleSheafEquivalence_extendScalars_counit site projection N

example : α.hom = (mateEquiv aInt a).symm β.hom :=
  moduleSheafEquivalence_extendScalars_hom_eq_mate site projection

private abbrev origin : singleton := ⟨(0 : Fin 2), rfl⟩
private abbrev value : whole.unop → ℤ × ℤ := fun _ ↦ (5, 11)
private abbrev unitProjection : sourceUnit ⟶ B.obj targetUnit :=
  SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Opens space)) opMap
private abbrev collapse : L.obj sourceUnit ⟶ targetUnit :=
  SheafOfModules.pullbackObjUnitToUnit (F := 𝟭 (Opens space)) opMap

private lemma unit_through_collapse : a.unit.app sourceUnit ≫ B.map collapse = unitProjection :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit opMap

example : L.map unitProjection ≫ a.counit.app targetUnit = collapse := rfl

example : ((a.unit.app sourceUnit ≫ B.map collapse).val.app onePoint
    (sourceUnit.val.map restriction value)) origin = 5 :=
  (congrArg (fun g : sourceUnit ⟶ B.obj targetUnit ↦
    (g.val.app onePoint (sourceUnit.val.map restriction value)) origin) unit_through_collapse).trans
    rfl

private abbrev counitSource := L.obj (B.obj targetUnit)

private def counitGenerator : counitSource.val.obj onePoint :=
  (a.unit.app (B.obj targetUnit)).val.app onePoint (fun _ ↦ (2 : ℤ))

private lemma counit_on_generator :
    ((a.counit.app targetUnit).val.app onePoint counitGenerator) origin = 2 :=
  congrArg (fun g : B.obj targetUnit ⟶ B.obj targetUnit ↦
    (g.val.app onePoint (fun _ ↦ (2 : ℤ))) origin) (a.right_triangle_components targetUnit)

private def threeTimesGenerator : counitSource.val.obj onePoint :=
  @SMul.smul (targetRing.obj.obj onePoint) (counitSource.val.obj onePoint)
    (counitSource.val.obj onePoint).isModule.toSMul (fun _ ↦ (3 : ℤ)) counitGenerator

private lemma native_counit_on_scaled :
    ((a.counit.app targetUnit).val.app onePoint threeTimesGenerator) origin = 6 := by
  have h := congrArg (fun x : targetUnit.val.obj onePoint ↦ x origin)
    (((a.counit.app targetUnit).val.app onePoint).hom.map_smul
      (fun _ ↦ (3 : ℤ)) counitGenerator)
  change ((a.counit.app targetUnit).val.app onePoint threeTimesGenerator) origin =
    3 * ((a.counit.app targetUnit).val.app onePoint counitGenerator) origin at h
  exact h.trans (congrArg (fun n : ℤ ↦ 3 * n) counit_on_generator)

private def transportedUnitReadback : sourceUnit ⟶ B.obj targetUnit :=
  E.counitIso.inv.app sourceUnit ≫
    E.functor.map (aInt.unit.app M) ≫ β.hom.app (internalL.obj M) ≫
    B.map (α.inv.app M) ≫ B.map (L.map (E.counitIso.hom.app sourceUnit)) ≫ B.map collapse

private lemma transported_unit_readback :
    transportedUnitReadback = a.unit.app sourceUnit ≫ B.map collapse := by
  let j := E.counitIso.inv.app sourceUnit
  let i := E.counitIso.hom.app sourceUnit
  let k := B.map (L.map i) ≫ B.map collapse
  let p := E.functor.map (aInt.unit.app M)
  let b := β.hom.app (internalL.obj M)
  let t := B.map (α.inv.app M) ≫ k
  have hstep : p ≫ b = a.unit.app (E.functor.obj M) ≫ B.map (α.hom.app M) :=
    moduleSheafEquivalence_extendScalars_unit site projection M
  calc
    transportedUnitReadback = j ≫ (p ≫ b) ≫ t :=
      congrArg (fun g ↦ j ≫ g) (Category.assoc p b t).symm
    _ = j ≫ (a.unit.app (E.functor.obj M) ≫ B.map (α.hom.app M)) ≫ t :=
      congrArg (fun g ↦ j ≫ g ≫ t) hstep
    _ = j ≫ a.unit.app (E.functor.obj M) ≫
        B.map (α.hom.app M) ≫ B.map (α.inv.app M) ≫ k :=
      congrArg (fun g ↦ j ≫ g) (Category.assoc _ _ t)
    _ = j ≫ a.unit.app (E.functor.obj M) ≫ k :=
      congrArg (fun g ↦ j ≫ a.unit.app (E.functor.obj M) ≫ g)
        ((B.mapIso (α.app M)).hom_inv_id_assoc k)
    _ = (j ≫ a.unit.app (E.functor.obj M)) ≫ k := (Category.assoc _ _ k).symm
    _ = (a.unit.app sourceUnit ≫ B.map (L.map j)) ≫ k :=
      congrArg (fun g ↦ g ≫ k) (a.unit_naturality j).symm
    _ = a.unit.app sourceUnit ≫ B.map (L.map j) ≫ k := Category.assoc _ _ k
    _ = a.unit.app sourceUnit ≫ B.map collapse :=
      congrArg (fun g ↦ a.unit.app sourceUnit ≫ g)
        (((L ⋙ B).mapIso (E.counitIso.app sourceUnit)).inv_hom_id_assoc (B.map collapse))

example : (transportedUnitReadback.val.app onePoint
    (sourceUnit.val.map restriction value)) origin = 5 :=
  (congrArg (fun g : sourceUnit ⟶ B.obj targetUnit ↦
    (g.val.app onePoint (sourceUnit.val.map restriction value)) origin)
      (transported_unit_readback.trans unit_through_collapse)).trans rfl

private def transportedCounitReadback : counitSource ⟶ targetUnit :=
  L.map (B.map (E'.counitIso.inv.app targetUnit)) ≫ L.map (β.inv.app N) ≫
    α.hom.app (internalB.obj N) ≫ E'.functor.map (aInt.counit.app N) ≫
    E'.counitIso.hom.app targetUnit

private lemma transported_counit_readback :
    transportedCounitReadback = a.counit.app targetUnit := by
  let j := E'.counitIso.inv.app targetUnit
  let i := E'.counitIso.hom.app targetUnit
  have hnat : L.map (B.map j) ≫ a.counit.app (E'.functor.obj N) =
      a.counit.app targetUnit ≫ j := a.counit.naturality j
  have hstep := congrArg (fun g ↦ L.map (B.map j) ≫ L.map (β.inv.app N) ≫ g ≫ i)
    (moduleSheafEquivalence_extendScalars_counit site projection N).symm
  have hstart : transportedCounitReadback =
      L.map (B.map j) ≫ a.counit.app (E'.functor.obj N) ≫ i := by
    calc
      transportedCounitReadback = L.map (B.map j) ≫ L.map (β.inv.app N) ≫
          L.map (β.hom.app N) ≫ a.counit.app (E'.functor.obj N) ≫ i := by
        simpa only [transportedCounitReadback, Category.assoc, j, i] using hstep
      _ = L.map (B.map j) ≫ a.counit.app (E'.functor.obj N) ≫ i :=
        congrArg (fun g ↦ L.map (B.map j) ≫ g)
          ((L.mapIso (β.app N)).inv_hom_id_assoc (a.counit.app (E'.functor.obj N) ≫ i))
  have hpost : L.map (B.map j) ≫ a.counit.app (E'.functor.obj N) ≫ i =
      a.counit.app targetUnit ≫ j ≫ i :=
    (Category.assoc _ _ i).symm.trans
      ((congrArg (fun g ↦ g ≫ i) hnat).trans (Category.assoc _ _ i))
  exact hstart.trans (hpost.trans ((congrArg (fun g ↦ a.counit.app targetUnit ≫ g)
    (E'.counitIso.inv_hom_id_app targetUnit)).trans (Category.comp_id _)))

example : (transportedCounitReadback.val.app onePoint threeTimesGenerator) origin = 6 :=
  (congrArg (fun g : counitSource ⟶ targetUnit ↦
    (g.val.app onePoint threeTimesGenerator) origin) transported_counit_readback).trans
    native_counit_on_scaled

#print axioms CategoryTheory.ModuleObj.internalExtensionRestrictionAdjunction
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_extendScalars_hom_eq_mate
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_extendScalars_counit

end

end InternalModuleExtensionComparisonTests
