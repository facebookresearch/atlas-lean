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

public import MathlibExt.CategoryTheory.Tricategory.Endomorphism.Data

/-!
# Native staged endomorphisms and one-object delooping: cells

The four original modifications and all four original naturality equations
are retained at the Cells stage. Neither construction assumes K₅ or either
unit axiom. The hierarchy and its original chosen adjoint data are unchanged.
-/

@[expose] public section

namespace CategoryTheory.Tricategory.Endomorphism

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u u'

/-- Object pullback of all four actual modifications and their naturalities. -/
@[instance_reducible]
def pullbackCells {T : Type u} [TricategoryCells.{x, w, v, u} T]
    {S : Type u'} (F : S → T) : TricategoryCells.{x, w, v, u'} S where
  toTricategoryData := pullbackData F
  pentagonator {p q r s t} f g h i := TricategoryCells.pentagonator (B := T)
    (a := F p) (b := F q) (c := F r) (d := F s) (e := F t) f g h i
  pentagonator_naturality {p q r s t} {f f' g g' h h' i i'} u₁ u₂ u₃ u₄ :=
    TricategoryCells.pentagonator_naturality (B := T)
      (a := F p) (b := F q) (c := F r) (d := F s) (e := F t)
      (f := f) (f' := f') (g := g) (g' := g')
      (h := h) (h' := h') (i := i) (i' := i')
      u₁ u₂ u₃ u₄
  unitor {p q r} f g := TricategoryCells.unitor (B := T)
    (a := F p) (b := F q) (c := F r) f g
  unitor_naturality {p q r} {f f' g g'} u₁ u₂ :=
    TricategoryCells.unitor_naturality (B := T) (a := F p) (b := F q) (c := F r)
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂
  leftUnitorComp {p q r} f g := TricategoryCells.leftUnitorComp (B := T)
    (a := F p) (b := F q) (c := F r) f g
  leftUnitorComp_naturality {p q r} {f f' g g'} u₁ u₂ :=
    TricategoryCells.leftUnitorComp_naturality (B := T)
      (a := F p) (b := F q) (c := F r)
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂
  rightUnitorComp {p q r} f g := TricategoryCells.rightUnitorComp (B := T)
    (a := F p) (b := F q) (c := F r) f g
  rightUnitorComp_naturality {p q r} {f f' g g'} u₁ u₂ :=
    TricategoryCells.rightUnitorComp_naturality (B := T)
      (a := F p) (b := F q) (c := F r)
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂

/-- Monoidal Cells on the actual endomorphism bicategory. -/
@[instance_reducible]
def endomorphismCells {T : Type u} [TricategoryCells.{x, w, v, u} T]
    (a : T) : MonoidalBicategoryCells.{x, w, v} (a ⟶ a) where
  toMonoidalBicategoryData := endomorphismData a
  pentagonator f g h i := TricategoryCells.pentagonator (B := T)
    (a := a) (b := a) (c := a) (d := a) (e := a) f g h i
  pentagonator_naturality {f f' g g' h h' i i'} u₁ u₂ u₃ u₄ :=
    TricategoryCells.pentagonator_naturality (B := T)
      (a := a) (b := a) (c := a) (d := a) (e := a)
      (f := f) (f' := f') (g := g) (g' := g')
      (h := h) (h' := h') (i := i) (i' := i')
      u₁ u₂ u₃ u₄
  unitor f g := TricategoryCells.unitor (B := T) (a := a) (b := a) (c := a) f g
  unitor_naturality {f f' g g'} u₁ u₂ :=
    TricategoryCells.unitor_naturality (B := T) (a := a) (b := a) (c := a)
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂
  leftUnitorComp f g :=
    TricategoryCells.leftUnitorComp (B := T) (a := a) (b := a) (c := a) f g
  leftUnitorComp_naturality {f f' g g'} u₁ u₂ :=
    TricategoryCells.leftUnitorComp_naturality (B := T) (a := a) (b := a) (c := a)
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂
  rightUnitorComp f g :=
    TricategoryCells.rightUnitorComp (B := T) (a := a) (b := a) (c := a) f g
  rightUnitorComp_naturality {f f' g g'} u₁ u₂ :=
    TricategoryCells.rightUnitorComp_naturality (B := T) (a := a) (b := a) (c := a)
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂

/-- One-object tricategory Cells from monoidal Cells, before the three axioms. -/
@[instance_reducible]
def deloopCells (M : Type v) [Bicategory.{x, w} M]
    [MonoidalBicategoryCells.{x, w, v} M] :
    TricategoryCells.{x, w, v, u} PUnit.{u + 1} where
  toTricategoryData := deloopData M
  pentagonator {_ _ _ _ _} f g h i := MonoidalBicategoryCells.pentagonator f g h i
  pentagonator_naturality {_ _ _ _ _} {f f' g g' h h' i i'} u₁ u₂ u₃ u₄ :=
    MonoidalBicategoryCells.pentagonator_naturality
      (f := f) (f' := f') (g := g) (g' := g')
      (h := h) (h' := h') (i := i) (i' := i')
      u₁ u₂ u₃ u₄
  unitor {_ _ _} f g := MonoidalBicategoryCells.unitor f g
  unitor_naturality {_ _ _} {f f' g g'} u₁ u₂ :=
    MonoidalBicategoryCells.unitor_naturality
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂
  leftUnitorComp {_ _ _} f g := MonoidalBicategoryCells.leftUnitorComp f g
  leftUnitorComp_naturality {_ _ _} {f f' g g'} u₁ u₂ :=
    MonoidalBicategoryCells.leftUnitorComp_naturality
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂
  rightUnitorComp {_ _ _} f g := MonoidalBicategoryCells.rightUnitorComp f g
  rightUnitorComp_naturality {_ _ _} {f f' g g'} u₁ u₂ :=
    MonoidalBicategoryCells.rightUnitorComp_naturality
      (f := f) (f' := f') (g := g) (g' := g')
      u₁ u₂

section EndomorphismReadbacks

variable {T : Type u} [TricategoryCells.{x, w, v, u} T] (a : T)

@[simp] theorem endomorphismCells_data :
    (endomorphismCells a).toMonoidalBicategoryData = endomorphismData a := rfl

@[simp] theorem endomorphismCells_pentagonator (f g h i : a ⟶ a) :
    (endomorphismCells a).pentagonator f g h i =
      TricategoryCells.pentagonator (B := T)
        (a := a) (b := a) (c := a) (d := a) (e := a) f g h i := rfl

@[simp] theorem endomorphismCells_pentagonator_hom (f g h i : a ⟶ a) :
    ((endomorphismCells a).pentagonator f g h i).hom =
      (TricategoryCells.pentagonator (B := T)
        (a := a) (b := a) (c := a) (d := a) (e := a) f g h i).hom := rfl

@[simp] theorem endomorphismCells_pentagonator_inv (f g h i : a ⟶ a) :
    ((endomorphismCells a).pentagonator f g h i).inv =
      (TricategoryCells.pentagonator (B := T)
        (a := a) (b := a) (c := a) (d := a) (e := a) f g h i).inv := rfl

@[simp] theorem endomorphismCells_unitor (f g : a ⟶ a) :
    (endomorphismCells a).unitor f g =
      TricategoryCells.unitor (B := T) (a := a) (b := a) (c := a) f g := rfl

@[simp] theorem endomorphismCells_unitor_hom (f g : a ⟶ a) :
    ((endomorphismCells a).unitor f g).hom =
      (TricategoryCells.unitor (B := T) (a := a) (b := a) (c := a) f g).hom := rfl

@[simp] theorem endomorphismCells_unitor_inv (f g : a ⟶ a) :
    ((endomorphismCells a).unitor f g).inv =
      (TricategoryCells.unitor (B := T) (a := a) (b := a) (c := a) f g).inv := rfl

@[simp] theorem endomorphismCells_leftUnitorComp (f g : a ⟶ a) :
    (endomorphismCells a).leftUnitorComp f g =
      TricategoryCells.leftUnitorComp (B := T) (a := a) (b := a) (c := a) f g := rfl

@[simp] theorem endomorphismCells_leftUnitorComp_hom (f g : a ⟶ a) :
    ((endomorphismCells a).leftUnitorComp f g).hom =
      (TricategoryCells.leftUnitorComp (B := T) (a := a) (b := a) (c := a) f g).hom := rfl

@[simp] theorem endomorphismCells_leftUnitorComp_inv (f g : a ⟶ a) :
    ((endomorphismCells a).leftUnitorComp f g).inv =
      (TricategoryCells.leftUnitorComp (B := T) (a := a) (b := a) (c := a) f g).inv := rfl

@[simp] theorem endomorphismCells_rightUnitorComp (f g : a ⟶ a) :
    (endomorphismCells a).rightUnitorComp f g =
      TricategoryCells.rightUnitorComp (B := T) (a := a) (b := a) (c := a) f g := rfl

@[simp] theorem endomorphismCells_rightUnitorComp_hom (f g : a ⟶ a) :
    ((endomorphismCells a).rightUnitorComp f g).hom =
      (TricategoryCells.rightUnitorComp (B := T) (a := a) (b := a) (c := a) f g).hom := rfl

@[simp] theorem endomorphismCells_rightUnitorComp_inv (f g : a ⟶ a) :
    ((endomorphismCells a).rightUnitorComp f g).inv =
      (TricategoryCells.rightUnitorComp (B := T) (a := a) (b := a) (c := a) f g).inv := rfl

end EndomorphismReadbacks

section DeloopReadbacks

variable (M : Type v) [Bicategory.{x, w} M]
variable [m : MonoidalBicategoryCells.{x, w, v} M]

@[simp] theorem deloopCells_data :
    (deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).toTricategoryData =
      (deloopData M : TricategoryData.{x, w, v, u} PUnit.{u + 1}) := rfl

@[simp] theorem deloopCells_pentagonator (p q r s t : PUnit.{u + 1}) (f g h i : M) :
    (deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).pentagonator
        (a := p) (b := q) (c := r) (d := s) (e := t) f g h i = m.pentagonator f g h i := rfl

@[simp] theorem deloopCells_pentagonator_hom (p q r s t : PUnit.{u + 1}) (f g h i : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).pentagonator
        (a := p) (b := q) (c := r) (d := s) (e := t) f g h i).hom =
          (m.pentagonator f g h i).hom := rfl

@[simp] theorem deloopCells_pentagonator_inv (p q r s t : PUnit.{u + 1}) (f g h i : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).pentagonator
        (a := p) (b := q) (c := r) (d := s) (e := t) f g h i).inv =
          (m.pentagonator f g h i).inv := rfl

@[simp] theorem deloopCells_unitor (p q r : PUnit.{u + 1}) (f g : M) :
    (deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).unitor
        (a := p) (b := q) (c := r) f g = m.unitor f g := rfl

@[simp] theorem deloopCells_unitor_hom (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).unitor
        (a := p) (b := q) (c := r) f g).hom = (m.unitor f g).hom := rfl

@[simp] theorem deloopCells_unitor_inv (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).unitor
        (a := p) (b := q) (c := r) f g).inv = (m.unitor f g).inv := rfl

@[simp] theorem deloopCells_leftUnitorComp (p q r : PUnit.{u + 1}) (f g : M) :
    (deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).leftUnitorComp
        (a := p) (b := q) (c := r) f g = m.leftUnitorComp f g := rfl

@[simp] theorem deloopCells_leftUnitorComp_hom (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).leftUnitorComp
        (a := p) (b := q) (c := r) f g).hom = (m.leftUnitorComp f g).hom := rfl

@[simp] theorem deloopCells_leftUnitorComp_inv (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).leftUnitorComp
        (a := p) (b := q) (c := r) f g).inv = (m.leftUnitorComp f g).inv := rfl

@[simp] theorem deloopCells_rightUnitorComp (p q r : PUnit.{u + 1}) (f g : M) :
    (deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).rightUnitorComp
        (a := p) (b := q) (c := r) f g = m.rightUnitorComp f g := rfl

@[simp] theorem deloopCells_rightUnitorComp_hom (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).rightUnitorComp
        (a := p) (b := q) (c := r) f g).hom = (m.rightUnitorComp f g).hom := rfl

@[simp] theorem deloopCells_rightUnitorComp_inv (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).rightUnitorComp
        (a := p) (b := q) (c := r) f g).inv = (m.rightUnitorComp f g).inv := rfl

/-- Whole recovered monoidal Cells, including the four naturality fields. -/
@[simp] theorem endomorphismCells_deloopCells :
    letI : TricategoryCells.{x, w, v, u} PUnit.{u + 1} := deloopCells M
    endomorphismCells (PUnit.unit : PUnit.{u + 1}) = m := rfl

end DeloopReadbacks

/-- Whole pointed Cells round trip, with no full tricategory hypothesis. -/
@[simp] theorem deloopCells_endomorphismCells {T : Type u}
    [TricategoryCells.{x, w, v, u} T] (a : T) :
    letI : MonoidalBicategoryCells.{x, w, v} (a ⟶ a) := endomorphismCells a
    (deloopCells (a ⟶ a) : TricategoryCells.{x, w, v, u'} PUnit.{u' + 1}) =
      pullbackCells (fun _ : PUnit.{u' + 1} => a) := rfl

end CategoryTheory.Tricategory.Endomorphism
