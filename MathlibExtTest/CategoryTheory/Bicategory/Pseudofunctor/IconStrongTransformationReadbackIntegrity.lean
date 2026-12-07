/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconStrongTransformation

/-!
# Ordinary clients of fixed-object icons as strong transformations

The clients below use the exported module through a plain import and cover its
own public declarations.

`WithObjects.onObjects` rewrites a pseudofunctor carrying an equality to a fixed
object function as a pseudofunctor with that object function literally: its
objects, Hom images, unit and compositor are read back as the original ones, and
`WithObjects.onObjects_eq` identifies the rewritten record with the original
pseudofunctor.

`Icon.normalizedStrong` turns an icon between two such pseudofunctors into a
strong transformation whose object components are the original identity
one-cells and whose naturality isomorphism is the original Hom comparison
between the original right and left unitors; both readbacks are used as stated,
at an arbitrary icon and at the identity and composite icons. `Icon.toStrongTrans`
is the same transformation with the two original pseudofunctors as source and
target.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory
open scoped Bicategory

namespace MathlibExtTest.IconStrongTransformationReadback

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

example {o : B → C} (F : Pseudofunctor.WithObjects o) : Pseudofunctor B C := F.onObjects

example {o : B → C} (F : Pseudofunctor.WithObjects o) (a : B) : F.onObjects.obj a = o a := rfl

example {o : B → C} (F : Pseudofunctor.WithObjects o) {a b : B} (f : a ⟶ b) :
    F.onObjects.map f = (F.homFunctor a b).obj f := rfl

example {o : B → C} (F : Pseudofunctor.WithObjects o) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.onObjects.map₂ η = (F.homFunctor a b).map η := rfl

example {o : B → C} (F : Pseudofunctor.WithObjects o) (a : B) :
    F.onObjects.mapId a = F.unit a := rfl

example {o : B → C} (F : Pseudofunctor.WithObjects o) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    F.onObjects.mapComp f g = F.compositor f g := rfl

example {o : B → C} (F : Pseudofunctor.WithObjects o) : F.onObjects = F.functor :=
  Pseudofunctor.WithObjects.onObjects_eq F

example {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G) :
    Pseudofunctor.StrongTrans F.onObjects G.onObjects := α.normalizedStrong

example {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G) (a : B) :
    α.normalizedStrong.app a = 𝟙 (o a) :=
  Pseudofunctor.Icon.normalizedStrong_app α a

example {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G)
    {a b : B} (f : a ⟶ b) :
    α.normalizedStrong.naturality f =
      (ρ_ ((F.homFunctor a b).obj f)) ≪≫ (α.homIso a b).app f ≪≫
        (λ_ ((G.homFunctor a b).obj f)).symm :=
  Pseudofunctor.Icon.normalizedStrong_naturality α f

example {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G)
    {a b : B} (f : a ⟶ b) :
    (α.normalizedStrong.naturality f).hom =
      (ρ_ ((F.homFunctor a b).obj f)).hom ≫ (α.homIso a b).hom.app f ≫
        (λ_ ((G.homFunctor a b).obj f)).inv :=
  congrArg Iso.hom (Pseudofunctor.Icon.normalizedStrong_naturality α f)

example {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G) :
    Pseudofunctor.StrongTrans F.functor G.functor := α.toStrongTrans

example {o : B → C} (F : Pseudofunctor.WithObjects o) (a : B) :
    (Pseudofunctor.Icon.refl F).normalizedStrong.app a = 𝟙 (o a) :=
  Pseudofunctor.Icon.normalizedStrong_app (Pseudofunctor.Icon.refl F) a

example {o : B → C} (F : Pseudofunctor.WithObjects o) {a b : B} (f : a ⟶ b) :
    (Pseudofunctor.Icon.refl F).normalizedStrong.naturality f =
      (ρ_ ((F.homFunctor a b).obj f)) ≪≫ ((Pseudofunctor.Icon.refl F).homIso a b).app f ≪≫
        (λ_ ((F.homFunctor a b).obj f)).symm :=
  Pseudofunctor.Icon.normalizedStrong_naturality (Pseudofunctor.Icon.refl F) f

example {o : B → C} {F G H : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G)
    (β : Pseudofunctor.Icon G H) (a : B) :
    (Pseudofunctor.Icon.comp α β).normalizedStrong.app a = 𝟙 (o a) :=
  Pseudofunctor.Icon.normalizedStrong_app (Pseudofunctor.Icon.comp α β) a

example {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G) :
    Pseudofunctor.StrongTrans G.onObjects F.onObjects := α.symm.normalizedStrong

#print axioms CategoryTheory.Pseudofunctor.WithObjects.onObjects
#print axioms CategoryTheory.Pseudofunctor.WithObjects.onObjects_eq
#print axioms CategoryTheory.Pseudofunctor.Icon.normalizedStrong
#print axioms CategoryTheory.Pseudofunctor.Icon.normalizedStrong_app
#print axioms CategoryTheory.Pseudofunctor.Icon.normalizedStrong_naturality
#print axioms CategoryTheory.Pseudofunctor.Icon.toStrongTrans

end MathlibExtTest.IconStrongTransformationReadback

end
