/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit

/-!
# Ordinary clients of equality whiskering and right-first unit coherence

The three bicategories have independent object, one-cell and two-cell universes.
Every comparison is a full native modification Iso. Mapped identity caps and
weak unitors are retained, including their inverse directions and the original
point dictionary. No strict target or additional coherence assumption is used.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.UnitCoherenceOrdinaryClient

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC wX vX uX wY vY uY

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

local instance nativeStrongTransCategory
    {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y] {F G : X ⥤ᵖ Y} :
    Category (StrongTrans F G) := StrongTrans.homCategory

example {F F' : A ⥤ᵖ B} (h : F = F') (G : B ⥤ᵖ C) :
    pfWhiskerRight (eqToHom h) G ≅
      eqToHom (congrArg (fun K : A ⥤ᵖ B => K.comp G) h) :=
  pfWhiskerRightEqToHom h G

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    pfWhiskerRightEqToHom (rfl : F = F) G = pfWhiskerRightOne F G :=
  pfWhiskerRightEqToHom_refl F G

example {F F' : A ⥤ᵖ B} (h : F = F') (G : B ⥤ᵖ C) (a : A) :
    HEq ((pfWhiskerRightEqToHom h G).hom.as.app a) (G.mapId (F.obj a)).hom :=
  pfWhiskerRightEqToHom_hom_app h G a

example {F F' : A ⥤ᵖ B} (h : F = F') (G : B ⥤ᵖ C) (a : A) :
    HEq ((pfWhiskerRightEqToHom h G).inv.as.app a) (G.mapId (F.obj a)).inv :=
  pfWhiskerRightEqToHom_inv_app h G a

example (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (h : G = G') :
    pfWhiskerLeft F (eqToHom h) ≅
      eqToHom (congrArg (fun K : B ⥤ᵖ C => F.comp K) h) :=
  pfWhiskerLeftEqToHom F h

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    pfWhiskerLeftEqToHom F (rfl : G = G) = Iso.refl (StrongTrans.id (F.comp G)) :=
  pfWhiskerLeftEqToHom_refl F G

example (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (h : G = G') (a : A) :
    HEq ((pfWhiskerLeftEqToHom F h).hom.as.app a) (𝟙 (𝟙 (G.obj (F.obj a)))) :=
  pfWhiskerLeftEqToHom_hom_app F h a

example (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (h : G = G') (a : A) :
    HEq ((pfWhiskerLeftEqToHom F h).inv.as.app a) (𝟙 (𝟙 (G.obj (F.obj a)))) :=
  pfWhiskerLeftEqToHom_inv_app F h a

example (F : A ⥤ᵖ B) : compCompIdInv F = eqToHom (comp_id' F).symm :=
  compCompIdInv_eqToHom F

example (F : A ⥤ᵖ B) : compCompIdHom F = eqToHom (comp_id' F) :=
  compCompIdHom_eqToHom F

example (F : A ⥤ᵖ B) : compIdCompHom F = eqToHom (id_comp' F) :=
  compIdCompHom_eqToHom F

example {T T1 T2 : A ⥤ᵖ B} (eR : T = T1) (eA : T1 = T2) (eL : T2 = T) :
    eqToHom eR ≫ (eqToHom eA ≫ eqToHom eL) ≅ StrongTrans.id T :=
  eqToHomLoopIso eR eA eL

example {T T1 T2 : A ⥤ᵖ B} (eR : T = T1) (eA : T1 = T2) (eL : T2 = T)
    (a : A) :
    HEq ((eqToHomLoopIso eR eA eL).hom.as.app a)
      ((𝟙 (T.obj a) ◁ (λ_ (𝟙 (T.obj a))).hom) ≫ (λ_ (𝟙 (T.obj a))).hom) :=
  eqToHomLoopIso_hom_app eR eA eL a

example {T T1 T2 : A ⥤ᵖ B} (eR : T = T1) (eA : T1 = T2) (eL : T2 = T)
    (a : A) :
    HEq ((eqToHomLoopIso eR eA eL).inv.as.app a)
      ((λ_ (𝟙 (T.obj a))).inv ≫ (𝟙 (T.obj a) ◁ (λ_ (𝟙 (T.obj a))).inv)) :=
  eqToHomLoopIso_inv_app eR eA eL a

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) : StrongTrans (F.comp G) (F.comp G) :=
  BicatUnit.source F G

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    BicatUnit.source F G ≅ StrongTrans.id (F.comp G) := BicatUnit.modIso F G

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (BicatUnit.modIso F G).hom ≫ (BicatUnit.modIso F G).inv =
      𝟙 (BicatUnit.source F G) := Iso.hom_inv_id _

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (BicatUnit.modIso F G).inv ≫ (BicatUnit.modIso F G).hom =
      𝟙 (StrongTrans.id (F.comp G)) := Iso.inv_hom_id _

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    let H := (Pseudofunctor.id B).comp G
    let x := G.obj (F.obj a)
    let i : x ⟶ x := 𝟙 x
    ((G.map (𝟙 (F.obj a)) ≫ i) ≫ (i ≫ (H.map (𝟙 (F.obj a)) ≫ i))) ≅ i :=
  BicatUnit.pointIso F G a

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    modIsoApp (BicatUnit.modIso F G) a =
      eqToIso (BicatUnit.source_app F G a) ≪≫ BicatUnit.pointIso F G a :=
  BicatUnit.modIsoApp_eq_pointIso F G a

end CategoryTheory.Pseudofunctor.UnitCoherenceOrdinaryClient

#print axioms CategoryTheory.Pseudofunctor.pfWhiskerRightEqToHom
#print axioms CategoryTheory.Pseudofunctor.pfWhiskerLeftEqToHom
#print axioms CategoryTheory.Pseudofunctor.BicatUnit.modIso
#print axioms CategoryTheory.Pseudofunctor.BicatUnit.pointIso
