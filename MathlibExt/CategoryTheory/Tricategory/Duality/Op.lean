/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# `TriDual.Op`: the opposite tricategory

`TriDual.Op B` is the opposite tricategory with 1-cells reversed, following Gurski Definition 3.2.1.

-/

@[expose] public section

namespace CategoryTheory

namespace TriDual

open Bicategory TricategoryStruct

universe x w v u

/-- `TriDual.Op B` is `B` with 1-cells reversed. Plain `def` for `rfl` transparency
but opaque to typeclass search. -/
def Op (B : Type u) : Type u := B

namespace Op

variable {B : Type u}

/-- View an object of `B` as an object of `TriDual.Op B`. -/
@[reducible] def of (a : B) : Op B := a

/-- View an object of `TriDual.Op B` as an object of `B`. -/
@[reducible] def unop (a : Op B) : B := a

theorem of_unop (a : Op B) : of (unop a) = a := rfl
theorem unop_of (a : B) : unop (of a) = a := rfl

theorem op_op : Op (Op B) = B := rfl
theorem op_of_eq (a : B) : (of a : Op B) = a := rfl
theorem unop_eq (a : Op B) : (unop a : B) = a := rfl

section Struct

variable [TricategoryStruct.{x, w, v, u} B]

instance quiver : Quiver.{v} (Op B) where
  Hom a b := @Quiver.Hom B TricategoryStruct.toQuiver (unop b) (unop a)

/-- `comp'` for `TriDual.Op B` as `Prod.swap ⋙ comp'`. Composite form resolves compositor
before pseudofunctor axioms and supports definitional tests. -/
def comp'Op {a b c : Op B} :
    ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) :=
  let S := Bicategory.Prod.swap ((a : Op B) ⟶ b) ((b : Op B) ⟶ c)
  S.toStrictlyUnitaryPseudofunctor.toPseudofunctor.comp
    (TricategoryStruct.comp' (B := B))

instance tricategoryStruct : TricategoryStruct.{x, w, v, u} (Op B) where
  homBicategory a b := TricategoryStruct.homBicategory (B := B) (unop b) (unop a)
  id' a := TricategoryStruct.id' (B := B) (unop a)
  comp' := comp'Op

/-- Hom bicategories are shared on the nose. -/
theorem homBicategory_eq (a b : B) :
    TricategoryStruct.homBicategory (B := Op B) (of a) (of b) =
    TricategoryStruct.homBicategory (B := B) b a := rfl

/-- A 1-cell of `TriDual.Op B` is a 1-cell of `B` reversed. -/
theorem hom_eq (a b : B) : (of a ⟶ of b) = (b ⟶ a) := rfl

/-- A 2-cell of `TriDual.Op B` is a 2-cell of `B`. -/
theorem hom₂_eq {a b : B} (f g : b ⟶ a) :
    ((f : of a ⟶ of b) ⟶ (g : of a ⟶ of b)) = (f ⟶ g) := rfl

/-- Composition is reversed on the nose. -/
theorem comp_eq {a b c : B} (f : b ⟶ a) (g : c ⟶ b) :
    ((f : of a ⟶ of b) ≫ (g : of b ⟶ of c) : of a ⟶ of c) = (g ≫ f : c ⟶ a) := rfl

/-- Identities agree. -/
theorem id_eq (a : B) : (𝟙 (of a) : of a ⟶ of a) = (𝟙 a : a ⟶ a) := rfl

/-- Whiskering swaps sides on the nose. -/
theorem whiskerLeft_eq {A' B' C' : Op B} (f : A' ⟶ B') {g h : B' ⟶ C'} (η : g ⟶ h) :
    whiskerLeft₂ (B := Op B) f η = whiskerRight₂ (B := B) η f := rfl

theorem whiskerRight_eq {A' B' C' : Op B} {f g : A' ⟶ B'} (η : f ⟶ g) (h : B' ⟶ C') :
    whiskerRight₂ (B := Op B) η h = whiskerLeft₂ (B := B) h η := rfl

/-- `comp'` itself is shared at swapped arguments. -/
theorem comp'_obj_eq (A' B' C' : Op B) (f : A' ⟶ B') (g : B' ⟶ C') :
    (TricategoryStruct.comp' (B := Op B)).obj (f, g) =
    (TricategoryStruct.comp' (B := B)).obj (g, f) := rfl

section Transparency

variable {a b c : B}

example : TricategoryStruct.homBicategory (B := Op B) (of a) (of b) =
    TricategoryStruct.homBicategory (B := B) b a := rfl

example (f g : b ⟶ a) : ((f : of a ⟶ of b) ⟶ (g : of a ⟶ of b)) = (f ⟶ g) := rfl

example (f : b ⟶ a) (g : c ⟶ b) :
    ((f : of a ⟶ of b) ≫ (g : of b ⟶ of c) : of a ⟶ of c) = (g ≫ f : c ⟶ a) := rfl

example : (𝟙 (of a) : of a ⟶ of a) = (𝟙 a : a ⟶ a) := rfl

example (A' B' C' : Op B) (f : A' ⟶ B') {g h : B' ⟶ C'} (η : g ⟶ h) :
    whiskerLeft₂ (B := Op B) f η = whiskerRight₂ (B := B) η f := rfl

example (A' B' C' : Op B) {f g : A' ⟶ B'} (η : f ⟶ g) (h : B' ⟶ C') :
    whiskerRight₂ (B := Op B) η h = whiskerLeft₂ (B := B) h η := rfl

example (A' B' C' : Op B) (f : A' ⟶ B') (g : B' ⟶ C') :
    (TricategoryStruct.comp' (B := Op B)).obj (f, g) =
    (TricategoryStruct.comp' (B := B)).obj (g, f) := rfl

end Transparency

section Involution

example : Op (Op B) = B := rfl

example (a b : Op (Op B)) : (a ⟶ b) = ((a : Op B) ⟶ (b : Op B)) := rfl

end Involution

end Struct

end Op

end TriDual

end CategoryTheory
