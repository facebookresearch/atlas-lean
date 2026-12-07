/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Endomorphism.Struct

/-!
# Native staged endomorphisms and one-object delooping: chosen data

Both directions retain the entire original associator and unitor adjoint
equivalences. In particular, no inverse is reconstructed and no chosen unit
or counit is changed. Object reindexing supplies the pointed whole round trip.
-/

@[expose] public section

namespace CategoryTheory.Tricategory.Endomorphism

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u u'

/-- Object pullback of the complete original chosen tricategory data. -/
@[instance_reducible]
def pullbackData {T : Type u} [TricategoryData.{x, w, v, u} T]
    {S : Type u'} (F : S → T) : TricategoryData.{x, w, v, u'} S where
  toTricategoryStruct := pullbackStruct F
  associator {p q r s} := TricategoryData.associator (B := T)
    (a := F p) (b := F q) (c := F r) (d := F s)
  leftUnitor {p q} := TricategoryData.leftUnitor (B := T) (a := F p) (b := F q)
  rightUnitor {p q} := TricategoryData.rightUnitor (B := T) (a := F p) (b := F q)

/-- The monoidal data on the original endomorphism bicategory, retaining
all three original chosen adjoint equivalences. -/
@[instance_reducible]
def endomorphismData {T : Type u} [TricategoryData.{x, w, v, u} T]
    (a : T) : MonoidalBicategoryData.{x, w, v} (a ⟶ a) where
  toMonoidalBicategoryStruct := endomorphismStruct a
  assoc := TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)
  lUnitor := TricategoryData.leftUnitor (B := T) (a := a) (b := a)
  rUnitor := TricategoryData.rightUnitor (B := T) (a := a) (b := a)

/-- One-object delooping with the very same chosen associator and unitors. -/
@[instance_reducible]
def deloopData (M : Type v) [Bicategory.{x, w} M]
    [MonoidalBicategoryData.{x, w, v} M] :
    TricategoryData.{x, w, v, u} PUnit.{u + 1} where
  toTricategoryStruct := deloopStruct M
  associator {_ _ _ _} := MonoidalBicategoryData.assoc (M := M)
  leftUnitor {_ _} := MonoidalBicategoryData.lUnitor (M := M)
  rightUnitor {_ _} := MonoidalBicategoryData.rUnitor (M := M)

section EndomorphismReadbacks

variable {T : Type u} [TricategoryData.{x, w, v, u} T] (a : T)

@[simp] theorem endomorphismData_struct :
    (endomorphismData a).toMonoidalBicategoryStruct = endomorphismStruct a := rfl

@[simp] theorem endomorphismData_assoc :
    (endomorphismData a).assoc =
      TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a) := rfl

@[simp] theorem endomorphismData_lUnitor :
    (endomorphismData a).lUnitor =
      TricategoryData.leftUnitor (B := T) (a := a) (b := a) := rfl

@[simp] theorem endomorphismData_rUnitor :
    (endomorphismData a).rUnitor =
      TricategoryData.rightUnitor (B := T) (a := a) (b := a) := rfl

@[simp] theorem endomorphismData_assoc_hom :
    (endomorphismData a).assoc.hom =
      (TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)).hom := rfl

@[simp] theorem endomorphismData_assoc_inv :
    (endomorphismData a).assoc.inv =
      (TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)).inv := rfl

@[simp] theorem endomorphismData_assoc_unit :
    (endomorphismData a).assoc.unit =
      (TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)).unit := rfl

@[simp] theorem endomorphismData_assoc_counit :
    (endomorphismData a).assoc.counit =
      (TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)).counit := rfl

@[simp] theorem endomorphismData_lUnitor_hom :
    (endomorphismData a).lUnitor.hom =
      (TricategoryData.leftUnitor (B := T) (a := a) (b := a)).hom := rfl

@[simp] theorem endomorphismData_lUnitor_inv :
    (endomorphismData a).lUnitor.inv =
      (TricategoryData.leftUnitor (B := T) (a := a) (b := a)).inv := rfl

@[simp] theorem endomorphismData_lUnitor_unit :
    (endomorphismData a).lUnitor.unit =
      (TricategoryData.leftUnitor (B := T) (a := a) (b := a)).unit := rfl

@[simp] theorem endomorphismData_lUnitor_counit :
    (endomorphismData a).lUnitor.counit =
      (TricategoryData.leftUnitor (B := T) (a := a) (b := a)).counit := rfl

@[simp] theorem endomorphismData_rUnitor_hom :
    (endomorphismData a).rUnitor.hom =
      (TricategoryData.rightUnitor (B := T) (a := a) (b := a)).hom := rfl

@[simp] theorem endomorphismData_rUnitor_inv :
    (endomorphismData a).rUnitor.inv =
      (TricategoryData.rightUnitor (B := T) (a := a) (b := a)).inv := rfl

@[simp] theorem endomorphismData_rUnitor_unit :
    (endomorphismData a).rUnitor.unit =
      (TricategoryData.rightUnitor (B := T) (a := a) (b := a)).unit := rfl

@[simp] theorem endomorphismData_rUnitor_counit :
    (endomorphismData a).rUnitor.counit =
      (TricategoryData.rightUnitor (B := T) (a := a) (b := a)).counit := rfl

theorem endomorphismData_assoc_app (f g h : a ⟶ a) :
    (endomorphismData a).assoc.hom.app (f, g, h) = TricategoryData.assoc₂ (B := T)
      (a := a) (b := a) (c := a) (d := a) f g h := rfl

@[simp] theorem endomorphismData_assoc_inv_app (f g h : a ⟶ a) :
    (endomorphismData a).assoc.inv.app (f, g, h) =
      (TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)).inv.app
        (f, g, h) := rfl

theorem endomorphismData_lUnitor_app (f : a ⟶ a) :
    (endomorphismData a).lUnitor.hom.app f = TricategoryData.lUnit₂ (B := T)
      (a := a) (b := a) f := rfl

theorem endomorphismData_lUnitor_inv_app (f : a ⟶ a) :
    (endomorphismData a).lUnitor.inv.app f = TricategoryData.lUnit₂Inv (B := T)
      (a := a) (b := a) f := rfl

theorem endomorphismData_rUnitor_app (f : a ⟶ a) :
    (endomorphismData a).rUnitor.hom.app f = TricategoryData.rUnit₂ (B := T)
      (a := a) (b := a) f := rfl

theorem endomorphismData_rUnitor_inv_app (f : a ⟶ a) :
    (endomorphismData a).rUnitor.inv.app f = TricategoryData.rUnit₂Inv (B := T)
      (a := a) (b := a) f := rfl

end EndomorphismReadbacks

section DeloopReadbacks

variable (M : Type v) [Bicategory.{x, w} M]
variable [m : MonoidalBicategoryData.{x, w, v} M]

@[simp] theorem deloopData_struct :
    (deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).toTricategoryStruct =
      (deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}) := rfl

@[simp] theorem deloopData_associator (p q r s : PUnit.{u + 1}) :
    (deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).associator
        (a := p) (b := q) (c := r) (d := s) =
      MonoidalBicategoryData.assoc (M := M) := rfl

@[simp] theorem deloopData_leftUnitor (p q : PUnit.{u + 1}) :
    (deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).leftUnitor
        (a := p) (b := q) = MonoidalBicategoryData.lUnitor (M := M) := rfl

@[simp] theorem deloopData_rightUnitor (p q : PUnit.{u + 1}) :
    (deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).rightUnitor
        (a := p) (b := q) = MonoidalBicategoryData.rUnitor (M := M) := rfl

@[simp] theorem deloopData_associator_hom (p q r s : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).associator
        (a := p) (b := q) (c := r) (d := s)).hom = m.assoc.hom := rfl

@[simp] theorem deloopData_associator_inv (p q r s : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).associator
        (a := p) (b := q) (c := r) (d := s)).inv = m.assoc.inv := rfl

@[simp] theorem deloopData_associator_unit (p q r s : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).associator
        (a := p) (b := q) (c := r) (d := s)).unit = m.assoc.unit := rfl

@[simp] theorem deloopData_associator_counit (p q r s : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).associator
        (a := p) (b := q) (c := r) (d := s)).counit = m.assoc.counit := rfl

@[simp] theorem deloopData_leftUnitor_hom (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).leftUnitor
        (a := p) (b := q)).hom = m.lUnitor.hom := rfl

@[simp] theorem deloopData_leftUnitor_inv (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).leftUnitor
        (a := p) (b := q)).inv = m.lUnitor.inv := rfl

@[simp] theorem deloopData_leftUnitor_unit (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).leftUnitor
        (a := p) (b := q)).unit = m.lUnitor.unit := rfl

@[simp] theorem deloopData_leftUnitor_counit (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).leftUnitor
        (a := p) (b := q)).counit = m.lUnitor.counit := rfl

@[simp] theorem deloopData_rightUnitor_hom (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).rightUnitor
        (a := p) (b := q)).hom = m.rUnitor.hom := rfl

@[simp] theorem deloopData_rightUnitor_inv (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).rightUnitor
        (a := p) (b := q)).inv = m.rUnitor.inv := rfl

@[simp] theorem deloopData_rightUnitor_unit (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).rightUnitor
        (a := p) (b := q)).unit = m.rUnitor.unit := rfl

@[simp] theorem deloopData_rightUnitor_counit (p q : PUnit.{u + 1}) :
    ((deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}).rightUnitor
        (a := p) (b := q)).counit = m.rUnitor.counit := rfl

/-- Whole equality of the recovered monoidal data, retaining all chosen
inverse naturalities, unit/counit modifications, and triangle proofs. -/
@[simp] theorem endomorphismData_deloopData :
    letI : TricategoryData.{x, w, v, u} PUnit.{u + 1} := deloopData M
    endomorphismData (PUnit.unit : PUnit.{u + 1}) = m := rfl

end DeloopReadbacks

/-- Whole pointed tricategory-data round trip. -/
@[simp] theorem deloopData_endomorphismData {T : Type u}
    [TricategoryData.{x, w, v, u} T] (a : T) :
    letI : MonoidalBicategoryData.{x, w, v} (a ⟶ a) := endomorphismData a
    (deloopData (a ⟶ a) : TricategoryData.{x, w, v, u'} PUnit.{u' + 1}) =
      pullbackData (fun _ : PUnit.{u' + 1} => a) := rfl

end CategoryTheory.Tricategory.Endomorphism
