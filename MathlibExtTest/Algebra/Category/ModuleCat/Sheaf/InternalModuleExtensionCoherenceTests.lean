/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleExtensionCoherence
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! Projection followed by diagonal is a nonidentity composite on the Sierpiński site. -/

open CategoryTheory Opposite TopologicalSpace Functor
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleExtensionCoherenceTests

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

private def diagonal : ringSheaf ⟶ pairSheaf :=
  ⟨{ app := fun U ↦ CommRingCat.ofHom (RingHom.pi fun x : U.unop ↦
       (Pi.evalRingHom (fun _ : U.unop ↦ ℤ) x).prod (Pi.evalRingHom (fun _ : U.unop ↦ ℤ) x))
     naturality := by intros; ext s; rfl }⟩

private abbrev composite : pairSheaf ⟶ pairSheaf := projection ≫ diagonal

private theorem nativeRight {R S : Sheaf site CommRingCat.{0}} (f : R ⟶ S) :
    (SheafOfModules.pushforward.{0} (F := 𝟭 (Opens space))
      (sameSiteScalarMap site f)).IsRightAdjoint := by
  let φ := sameSiteScalarMap site f
  let : (PresheafOfModules.pushforward.{0} (F := 𝟭 (Opens space)) φ.hom).IsRightAdjoint :=
    isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Opens space))
        (R := (underlyingRingSheaf site S).obj) (S := (underlyingRingSheaf site R).obj) φ.hom)
  exact (SheafOfModules.PullbackConstruction.adjunction.{0} (F := 𝟭 (Opens space)) φ).isRightAdjoint

attribute [local instance] nativeRight

private abbrev pairRing := underlyingRingSheaf site pairSheaf
private abbrev regular : SheafOfModules.{0} pairRing := SheafOfModules.unit pairRing
private abbrev E := moduleSheafEquivalence site pairSheaf
private abbrev M := E.inverse.obj regular
private abbrev X := E.functor.obj M
private abbrev L := sheafExtensionOfScalars site composite
private abbrev B := SheafOfModules.restrictScalars.{0} (sameSiteScalarMap site composite)
private abbrev a := sheafExtensionRestrictionAdjunction site composite
private abbrev α := moduleSheafEquivalence_extendScalars site composite
private abbrev ordinaryComp := sheafExtensionOfScalarsCompIso site projection diagonal
private abbrev internalComp := internalExtensionOfScalarsCompIso site projection diagonal
private abbrev source := (sheafExtensionOfScalars site projection ⋙
  sheafExtensionOfScalars site diagonal).obj X
private abbrev target := E.functor.obj ((internalExtensionOfScalars site projection ⋙
  internalExtensionOfScalars site diagonal).obj M)

private def successivePath : source ⟶ target :=
  (TwoSquare.vComp (moduleSheafEquivalence_extendScalars site projection).hom
    (moduleSheafEquivalence_extendScalars site diagonal).hom).app M

private def compositePath : source ⟶ target :=
  ordinaryComp.hom.app X ≫ α.hom.app M ≫ E.functor.map (internalComp.inv.app M)

private lemma paths_equal : successivePath = compositePath := by
  have h := NatTrans.congr_app
    (moduleSheafEquivalence_extendScalars_comp site projection diagonal) M
  simpa only [successivePath, compositePath, TwoSquare.whiskerLeft_app,
    TwoSquare.whiskerRight_app, Category.assoc] using h

example : (TwoSquare.whiskerLeft (TwoSquare.whiskerRight
    (moduleSheafEquivalence_extendScalars site (𝟙 pairSheaf)).hom
    (sheafExtensionOfScalarsIdIso site pairSheaf).inv)
    (internalExtensionOfScalarsIdIso site pairSheaf).hom).app M = 𝟙 X :=
  NatTrans.congr_app (moduleSheafEquivalence_extendScalars_id site pairSheaf) M

private abbrev collapse : L.obj regular ⟶ regular :=
  SheafOfModules.pullbackObjUnitToUnit (F := 𝟭 (Opens space)) (sameSiteScalarMap site composite)

private def observe : target ⟶ regular :=
  E.functor.map (internalComp.hom.app M) ≫ α.inv.app M ≫
    L.map (E.counitIso.hom.app regular) ≫ collapse

private def input : regular ⟶ B.obj source :=
  E.counitIso.inv.app regular ≫ a.unit.app X ≫ B.map (ordinaryComp.inv.app X)

set_option backward.isDefEq.respectTransparency false in
private lemma composite_observe :
    ordinaryComp.inv.app X ≫ compositePath ≫ observe =
      L.map (E.counitIso.hom.app regular) ≫ collapse := by
  simp only [compositePath, observe, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← E.functor.map_comp_assoc, Iso.inv_hom_id_app, E.functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app_assoc]

private def observeSuccessive : target ⟶ regular :=
  (moduleSheafEquivalence_extendScalars site diagonal).inv.app
      ((internalExtensionOfScalars site projection).obj M) ≫
    (sheafExtensionOfScalars site diagonal).map
      ((moduleSheafEquivalence_extendScalars site projection).inv.app M) ≫
    ordinaryComp.hom.app X ≫ L.map (E.counitIso.hom.app regular) ≫ collapse

set_option backward.isDefEq.respectTransparency false in
private lemma successive_observe :
    ordinaryComp.inv.app X ≫ successivePath ≫ observeSuccessive =
      L.map (E.counitIso.hom.app regular) ≫ collapse := by
  simp only [successivePath, observeSuccessive, TwoSquare.vComp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  let t := L.map (E.counitIso.hom.app regular) ≫ collapse
  have hmap := (sheafExtensionOfScalars site diagonal).map_id
    ((sheafExtensionOfScalars site projection).obj X)
  have h : (sheafExtensionOfScalars site diagonal).map
        (𝟙 ((sheafExtensionOfScalars site projection).obj X)) ≫ ordinaryComp.hom.app X ≫ t =
      ordinaryComp.hom.app X ≫ t :=
    (congrArg (fun q ↦ q ≫ ordinaryComp.hom.app X ≫ t) hmap).trans (Category.id_comp _)
  exact (congrArg (fun q ↦ ordinaryComp.inv.app X ≫ q) h).trans
    ((ordinaryComp.app X).inv_hom_id_assoc t)

set_option backward.isDefEq.respectTransparency false in
private lemma observed_path (path : source ⟶ regular)
    (hpath : ordinaryComp.inv.app X ≫ path = L.map (E.counitIso.hom.app regular) ≫ collapse) :
    input ≫ B.map path =
    SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Opens space))
      (sameSiteScalarMap site composite) := by
  let j := E.counitIso.inv.app regular
  let i := E.counitIso.hom.app regular
  let t := L.map i ≫ collapse
  have hnat : j ≫ a.unit.app X = a.unit.app regular ≫ B.map (L.map j) :=
    (a.unit_naturality j).symm
  have htail : B.map (L.map j) ≫ B.map t = B.map collapse :=
    (B.map_comp _ _).symm.trans
      (congrArg B.map ((L.mapIso (E.counitIso.app regular)).inv_hom_id_assoc collapse))
  calc
    _ = j ≫ a.unit.app X ≫ B.map (ordinaryComp.inv.app X ≫ path) := by
      simp only [input, j, Category.assoc, ← B.map_comp]
    _ = j ≫ a.unit.app X ≫ B.map t :=
      congrArg (fun q ↦ j ≫ a.unit.app X ≫ B.map q) hpath
    _ = (j ≫ a.unit.app X) ≫ B.map t := (Category.assoc _ _ _).symm
    _ = (a.unit.app regular ≫ B.map (L.map j)) ≫ B.map t :=
      congrArg (fun q ↦ q ≫ B.map t) hnat
    _ = a.unit.app regular ≫ B.map collapse :=
      (Category.assoc _ _ _).trans (congrArg (fun q ↦ a.unit.app regular ≫ q) htail)
    _ = _ := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

private lemma observed_composite : input ≫ B.map (compositePath ≫ observe) =
    SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Opens space))
      (sameSiteScalarMap site composite) :=
  observed_path _ composite_observe

private lemma observed_successive : input ≫ B.map (successivePath ≫ observeSuccessive) =
    SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Opens space))
      (sameSiteScalarMap site composite) :=
  observed_path _ successive_observe

private abbrev origin : singleton := ⟨(0 : Fin 2), rfl⟩
private abbrev other : whole.unop := ⟨(1 : Fin 2), Set.mem_univ _⟩
private def sample : whole.unop → ℤ × ℤ := fun x ↦
  if @Fin.val 2 x.1 = 0 then (5, 11) else (7, 13)

example : ((input ≫ B.map (compositePath ≫ observe)).val.app onePoint
    (regular.val.map restriction sample)) origin = ((5, 5) : ℤ × ℤ) :=
  (congrArg (fun q : regular ⟶ B.obj regular ↦
    (q.val.app onePoint (regular.val.map restriction sample)) origin) observed_composite).trans rfl

example : ((input ≫ B.map (successivePath ≫ observe)).val.app onePoint
    (regular.val.map restriction sample)) origin = ((5, 5) : ℤ × ℤ) :=
  (congrArg (fun q : source ⟶ target ↦
    ((input ≫ B.map (q ≫ observe)).val.app onePoint
      (regular.val.map restriction sample)) origin) paths_equal).trans
    ((congrArg (fun q : regular ⟶ B.obj regular ↦
      (q.val.app onePoint (regular.val.map restriction sample)) origin)
        observed_composite).trans rfl)

example : ((input ≫ B.map (compositePath ≫ observe)).val.app whole sample) other =
    ((7, 7) : ℤ × ℤ) :=
  (congrArg (fun q : regular ⟶ B.obj regular ↦ (q.val.app whole sample) other)
    observed_composite).trans rfl

private lemma independent_successive_singleton :
    ((input ≫ B.map (successivePath ≫ observeSuccessive)).val.app onePoint
      (regular.val.map restriction sample)) origin = ((5, 5) : ℤ × ℤ) :=
  (congrArg (fun q : regular ⟶ B.obj regular ↦
    (q.val.app onePoint (regular.val.map restriction sample)) origin) observed_successive).trans rfl

private lemma independent_successive_other :
    ((input ≫ B.map (successivePath ≫ observeSuccessive)).val.app whole sample) other =
      ((7, 7) : ℤ × ℤ) :=
  (congrArg (fun q : regular ⟶ B.obj regular ↦ (q.val.app whole sample) other)
    observed_successive).trans rfl

example : ((input ≫ B.map (successivePath ≫ observeSuccessive)).val.app onePoint
      (regular.val.map restriction sample)) origin ≠
    ((input ≫ B.map (successivePath ≫ observeSuccessive)).val.app whole sample) other :=
  fun h ↦ (by decide : ((5, 5) : ℤ × ℤ) ≠ (7, 7))
    (independent_successive_singleton.symm.trans (h.trans independent_successive_other))

#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_extendScalars_comp
#print axioms CategoryTheory.ModuleObj.moduleSheafEquivalence_extendScalars_id

end

end InternalModuleExtensionCoherenceTests
