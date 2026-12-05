/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.RightScalarComposition

/-! # Three-scalar associativity through the original right-module wrapper -/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe u v

namespace CategoryTheory.Mod.RightScalarAdjunction

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction oppositeColimits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B T U : C} [MonObj A] [MonObj B] [MonObj T] [MonObj U]

/-- Transport the actual restriction functor by the canonical equality comparison at `mop`. -/
def restrictionCongr {p p' : A ⟶ U} [IsMonHom p] [IsMonHom p'] (h : p = p') :
    restriction p ≅ restriction p' :=
  Functor.isoWhiskerLeft (wrapper U).inverse
    (Functor.isoWhiskerRight (Mod.restrictScalarsCongr (congrArg Quiver.Hom.mop h))
      (wrapper A).functor)

variable (p : A ⟶ B) [IsMonHom p] (q : B ⟶ T) [IsMonHom q] (r : T ⟶ U) [IsMonHom r]

/-- The two full restriction paths are the original canonical paths under the wrappers. -/
theorem restriction_associativity :
    Functor.whiskerRight (restrictionComp q r).hom (restriction p) ≫
        (restrictionComp p (q ≫ r)).hom =
      (Functor.associator (restriction r) (restriction q) (restriction p)).hom ≫
        Functor.whiskerLeft (restriction r) (restrictionComp p q).hom ≫
          (restrictionComp (p ≫ q) r).hom ≫
            (restrictionCongr (Category.assoc p q r)).hom := by
  apply NatTrans.ext
  funext V
  let E := (wrapper A).functor
  let X := (wrapper U).inverse.obj V
  let x := (Mod.comap p.mop).map ((Mod.restrictScalarsComp q.mop r.mop).hom.app X)
  let y := (Mod.restrictScalarsComp p.mop (q.mop ≫ r.mop)).hom.app X
  let s := (Mod.restrictScalarsComp p.mop q.mop).hom.app ((Mod.comap r.mop).obj X)
  let t := (Mod.restrictScalarsComp (p.mop ≫ q.mop) r.mop).hom.app X
  let e := (Mod.restrictScalarsCongr (Category.assoc p.mop q.mop r.mop)).hom.app X
  have h : x ≫ y = 𝟙 _ ≫ s ≫ t ≫ e :=
    congr_app (Mod.restrictScalars_associativity p.mop q.mop r.mop) X
  have h' : x ≫ y = s ≫ t ≫ e := h.trans (Category.id_comp _)
  change E.map x ≫ E.map y = (𝟙 _ ≫ E.map s ≫ E.map t ≫ E.map e)
  exact (E.map_comp x y).symm.trans ((E.congr_map h').trans
    ((E.map_comp s (t ≫ e)).trans ((congrArg (fun k => E.map s ≫ k) (E.map_comp t e)).trans
      (Category.id_comp _).symm)))

variable [HasColimitsOfSize.{0, 0} (RightCarrier B)] [HasColimitsOfSize.{0, 0} (RightCarrier T)]
  [HasColimitsOfSize.{0, 0} (RightCarrier U)]

/-- Transport the actual induction functor by the canonical equality comparison at `mop`. -/
def inductionCongr {f f' : A ⟶ U} [IsMonHom f] [IsMonHom f'] (h : f = f') :
    induction f ≅ induction f' :=
  Functor.isoWhiskerLeft (wrapper A).inverse
    (Functor.isoWhiskerRight (Mod.extendScalarsCongr (congrArg Quiver.Hom.mop h))
      (wrapper U).functor)

/-- First compose `p,q`, then `r`, then transport along scalar associativity. -/
abbrev inductionAssocLeft : (induction p ⋙ induction q) ⋙ induction r ⟶ induction (p ≫ q ≫ r) :=
  Functor.whiskerRight (inductionComp p q).hom (induction r) ≫
    (inductionComp (p ≫ q) r).hom ≫ (inductionCongr (Category.assoc p q r)).hom

/-- Reassociate the original functors first, then compose `q,r`, then `p`. -/
abbrev inductionAssocRight : (induction p ⋙ induction q) ⋙ induction r ⟶ induction (p ≫ q ≫ r) :=
  (Functor.associator (induction p) (induction q) (induction r)).hom ≫
    Functor.whiskerLeft (induction p) (inductionComp q r).hom ≫ (inductionComp p (q ≫ r)).hom

/-- The original induction associativity equation survives the actual wrappers. No new
left adjoint or comparison is selected. -/
theorem induction_associativity : inductionAssocLeft p q r = inductionAssocRight p q r := by
  apply NatTrans.ext
  funext M
  let E := (wrapper U).functor
  let X := (wrapper A).inverse.obj M
  let x := (Mod.extendScalars r.mop).map ((Mod.extendScalarsComp p.mop q.mop).hom.app X)
  let y := (Mod.extendScalarsComp (p.mop ≫ q.mop) r.mop).hom.app X
  let z := (Mod.extendScalarsCongr (Category.assoc p.mop q.mop r.mop)).hom.app X
  let s := (Mod.extendScalarsComp q.mop r.mop).hom.app ((Mod.extendScalars p.mop).obj X)
  let t := (Mod.extendScalarsComp p.mop (q.mop ≫ r.mop)).hom.app X
  have h : x ≫ y ≫ z = 𝟙 _ ≫ s ≫ t :=
    congr_app (Mod.extendScalars_associativity p.mop q.mop r.mop) X
  have h' : x ≫ y ≫ z = s ≫ t := h.trans (Category.id_comp _)
  change E.map x ≫ E.map y ≫ E.map z = 𝟙 _ ≫ E.map s ≫ E.map t
  exact ((congrArg (fun k => E.map x ≫ k) (E.map_comp y z).symm).trans
    (E.map_comp x (y ≫ z)).symm).trans ((E.congr_map h').trans
      ((E.map_comp s t).trans (Category.id_comp _).symm))

end CategoryTheory.Mod.RightScalarAdjunction
