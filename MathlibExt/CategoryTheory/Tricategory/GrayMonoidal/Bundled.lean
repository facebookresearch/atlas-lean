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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical

/-!
# The bundled category `Gray` of small strict 2-categories

Mathlib v4.31 has `CategoryTheory.Cat` (bundled categories, `Bundled Category.{v,u}`) but nothing
bundling bicategories.  `Bundled` carries exactly one typeclass, and a strict 2-category needs two
(`Bicategory` and `Bicategory.Strict`), so we use a plain structure.

Morphisms are `Gray.StrictFunctor`s from `Tricategory/Gray/StrictFunctor.lean`, whose action on
objects is a *parameter*; the bundled hom therefore has to package the object map with the functor.

The three laws of the `Category` instance are `rfl`.
-/

@[expose] public section

universe x w v x₁ w₁ v₁ x₂ w₂ v₂ x₃ w₃ v₃

namespace CategoryTheory.GrayMonoidal

open Bicategory CategoryTheory.Gray

/-- A small strict 2-category, bundled.  This is the analogue of `CategoryTheory.Cat`. -/
structure Gray where
  /-- The underlying type of objects. -/
  α : Type v
  /-- The bicategory structure. -/
  [bicategory : Bicategory.{x, w} α]
  /-- ... which is strict. -/
  [strict : @Bicategory.Strict α bicategory]

namespace Gray

instance : CoeSort Gray.{x, w, v} (Type v) := ⟨Gray.α⟩

attribute [instance] Gray.bicategory Gray.strict

/-- Bundle a strict 2-category. -/
abbrev of (A : Type v) [Bicategory.{x, w} A] [Bicategory.Strict A] : Gray.{x, w, v} := ⟨A⟩

/-- A possibly universe-heterogeneous morphism of `Gray`: a strict 2-functor together with its
action on objects.  The ordinary category structure below specializes both endpoints to the same
three Gray levels. -/
structure Hom (A : Gray.{x₁, w₁, v₁}) (B : Gray.{x₂, w₂, v₂}) where
  /-- The action on objects. -/
  obj : A → B
  /-- The strict 2-functor. -/
  functor : StrictFunctor A.α B.α obj

namespace Hom

@[ext]
lemma ext {A : Gray.{x₁, w₁, v₁}} {B : Gray.{x₂, w₂, v₂}} {F G : Hom A B}
    (h : F.obj = G.obj)
    (h₂ : HEq F.functor G.functor) : F = G := by
  cases F; cases G; cases h; cases h₂; rfl

/-- The identity morphism. -/
def id (A : Gray.{x₁, w₁, v₁}) : Hom A A := ⟨fun a => a, StrictFunctor.id⟩

/-- Composition. -/
def comp {A : Gray.{x₁, w₁, v₁}} {B : Gray.{x₂, w₂, v₂}}
    {C : Gray.{x₃, w₃, v₃}} (F : Hom A B) (G : Hom B C) : Hom A C :=
  ⟨fun a => G.obj (F.obj a), F.functor.comp G.functor⟩

end Hom

instance category : Category.{max v w x} Gray.{x, w, v} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  -- all three laws are `rfl`: object maps compose definitionally and `StrictFunctor`
  -- has definitional structure eta.
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_obj (A : Gray.{x, w, v}) (a : A) : (𝟙 A : Hom A A).obj a = a := rfl

@[simp] lemma comp_obj {A B C : Gray.{x, w, v}} (F : A ⟶ B) (G : B ⟶ C) (a : A) :
    (F ≫ G).obj a = G.obj (F.obj a) := rfl

/-! ### The unit object

The one-object, one-1-cell, one-2-cell 2-category is built directly from singleton types at three
independent universe levels. -/

/-- The terminal 2-category, candidate unit for the Gray tensor.

Reducible `PUnit` aliases would export the structures below as instances on raw `PUnit`.  Distinct
singleton wrappers keep the three universe levels independent and the instance heads disjoint; the
top-dimensional hom remains `PUnit`. -/
structure Terminal : Type v where

/-- The unique hom-2-category of `Terminal`. -/
structure TerminalHom : Type w where

instance : Category.{x} TerminalHom.{w} where
  Hom _ _ := PUnit.{x + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : Bicategory.{x, w} Terminal.{v} where
  Hom _ _ := TerminalHom
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

instance : Bicategory.Strict Terminal.{v} where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The unit of the (conjectural) Gray monoidal structure. -/
def unit : Gray.{x, w, v} := Gray.of Terminal

end Gray

end CategoryTheory.GrayMonoidal
