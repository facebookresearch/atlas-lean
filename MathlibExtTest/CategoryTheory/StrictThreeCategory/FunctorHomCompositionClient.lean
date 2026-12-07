/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Functor.Composition

/-!
# Hom pseudofunctors and graph maps of strict 3-functors

For strict 3-functors `F : C ⥤ D` and `G : D ⥤ E` of strict 3-categories:

* the hom pseudofunctor of `F` acts by `F.mapObj`, `F.mapTwo` and `F.mapThree`,
  and is strict;
* the induced graph map projects to that hom pseudofunctor, with object map
  `F.mapObj`, and is hom-strict;
* the identity strict 3-functor induces the identity graph map on objects,
  1-cells, 2-cells and 3-cells;
* the composite `F.comp G` induces the composite hom pseudofunctor and the
  composite graph map, on every cell dimension and on both constraints.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open CategoryTheory.StrictThreeCategory

namespace MathlibExtTest.StrictThreeCategory.FunctorHomComposition

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

variable {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
  {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
  {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
  (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E)

section HomProjections

example {a b : C.Obj} (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) F).obj f = F.mapOne f :=
  homPseudofunctor_obj F f

example {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    (homPseudofunctor (a := a) (b := b) F).map α = F.mapTwo α :=
  homPseudofunctor_map F α

example {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g} (Γ : C.Three α β) :
    (homPseudofunctor (a := a) (b := b) F).map₂ Γ = F.mapThree Γ :=
  homPseudofunctor_map₂ F Γ

end HomProjections

section GraphProjections

example (x : C.Obj) : (functorGraphHom F).obj x = F.mapObj x :=
  functorGraphHom_obj F x

example (x y : C.Obj) :
    (functorGraphHom F).homPf x y = homPseudofunctor (a := x) (b := y) F :=
  functorGraphHom_homPf F x y

example (x y : AsTricategory C) :
    ((functorGraphHom F).homPf x y).IsStrict :=
  functorGraphHom_homStrict F x y

end GraphProjections

section Identity

example {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).map α = α :=
  homPseudofunctor_id_map α

example (a b : C.Obj) (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).mapId f =
      Iso.refl _ :=
  homPseudofunctor_id_mapId a b f

example (a : AsTricategory C) :
    (functorGraphHom (StrictThreeFunctor.id C)).obj a =
      (Tricategory.GraphHom.id).obj a :=
  functorGraphHom_id_obj a

end Identity

section Composition

example {a b : C.Obj} {f g : C.One a b} (α : C.Two f g) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).map α =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).map α :=
  homPseudofunctor_comp_map F G α

example {a b : C.Obj} {f g : C.One a b} {α β : C.Two f g} (Γ : C.Three α β) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).map₂ Γ =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).map₂ Γ :=
  homPseudofunctor_comp_map₂ F G Γ

example (a b : C.Obj) (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).mapId f =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).mapId f :=
  homPseudofunctor_comp_mapId F G a b f

example (a b : C.Obj) {f g h : C.One a b} (α : C.Two f g) (β : C.Two g h) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).mapComp α β =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).mapComp α β :=
  homPseudofunctor_comp_mapComp F G a b α β

example (a : AsTricategory C) :
    (functorGraphHom (F.comp G)).obj a =
      ((functorGraphHom F).comp (functorGraphHom G)).obj a :=
  functorGraphHom_comp_obj F G a

example {a b : AsTricategory C} {f g : C.One a b} {α β : C.Two f g}
    (Γ : C.Three α β) :
    ((functorGraphHom (F.comp G)).homPf a b).map₂ Γ =
      (((functorGraphHom F).comp (functorGraphHom G)).homPf a b).map₂ Γ :=
  functorGraphHom_comp_hom_map₂ F G Γ

end Composition

end MathlibExtTest.StrictThreeCategory.FunctorHomComposition
