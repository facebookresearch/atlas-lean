/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Functor.Hom

/-!
# Identity and composition compatibility of the hom GraphHom layer (X5 Composition)

For `StrictThreeFunctor.id C`, the induced hom pseudofunctors and `functorGraphHom`
agree with the identity actions at objects and 1-, 2-, and 3-cells, with unit and
composition constraints matching the identity isos.

For composable `F : StrictThreeFunctor C D` and `G : StrictThreeFunctor D E`, the hom
pseudofunctor induced by `F.comp G` agrees with the composite of the hom pseudofunctors
at objects and 1-, 2-, and 3-cells, and its unit and composition constraints are
exactly `((homPseudofunctor F).comp (homPseudofunctor G)).mapId f` and
`((homPseudofunctor F).comp (homPseudofunctor G)).mapComp α β`; similarly
`functorGraphHom (F.comp G)` agrees with `(functorGraphHom F).comp (functorGraphHom G)`
at objects and hom actions.

All statements are componentwise to avoid brittle whole-structure equality over proof
fields; the constraint lemmas state exact equality with the pinned
`Pseudofunctor.comp` formula, proved from the strict-functor composition equalities.
These are the stable public lemmas the later strict-trihomomorphism layer can use.

Nonclaim: trihomomorphism comparison cells, modifications, and triequivalence remain
for later layers.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

open Bicategory

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

variable {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
  {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
  {E : StrictThreeCategory.{u₃, v₃, w₃, x₃}}
  (F : StrictThreeFunctor C D) (G : StrictThreeFunctor D E)

/-- Object action of the identity hom pseudofunctor is the identity. -/
@[simp]
public theorem homPseudofunctor_id_obj (a b : C.Obj) (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).obj f = f :=
  rfl

/-- 1-morphism action of the identity hom pseudofunctor is the identity. -/
@[simp]
public theorem homPseudofunctor_id_map {a b : C.Obj} {f g : C.One a b}
    (α : C.Two f g) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).map α = α :=
  rfl

/-- 2-morphism action of the identity hom pseudofunctor is the identity. -/
@[simp]
public theorem homPseudofunctor_id_map₂ {a b : C.Obj} {f g : C.One a b}
    {α β : C.Two f g} (Γ : C.Three α β) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).map₂ Γ = Γ :=
  rfl

/-- Unit constraint of the identity hom pseudofunctor is the identity iso. -/
public theorem homPseudofunctor_id_mapId (a b : C.Obj) (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).mapId f =
      Iso.refl _ :=
  rfl

/-- Composition constraint of the identity hom pseudofunctor is the identity iso. -/
public theorem homPseudofunctor_id_mapComp (a b : C.Obj)
    {f g h : C.One a b} (α : C.Two f g) (β : C.Two g h) :
    (homPseudofunctor (a := a) (b := b) (StrictThreeFunctor.id C)).mapComp α β =
      Iso.refl _ :=
  rfl

/-- Object action of the identity graph map matches the graph identity. -/
@[simp]
public theorem functorGraphHom_id_obj (a : AsTricategory C) :
    (functorGraphHom (StrictThreeFunctor.id C)).obj a =
      (Tricategory.GraphHom.id).obj a :=
  rfl

/-- Hom object action of the identity graph map matches the graph identity. -/
@[simp]
public theorem functorGraphHom_id_hom_obj (a b : AsTricategory C)
    (f : C.One a b) :
    ((functorGraphHom (StrictThreeFunctor.id C)).homPf a b).obj f =
      ((Tricategory.GraphHom.id).homPf a b).obj f :=
  rfl

/-- Hom 1-morphism action of the identity graph map matches the graph identity. -/
@[simp]
public theorem functorGraphHom_id_hom_map {a b : AsTricategory C}
    {f g : C.One a b} (α : C.Two f g) :
    ((functorGraphHom (StrictThreeFunctor.id C)).homPf a b).map α =
      ((Tricategory.GraphHom.id).homPf a b).map α :=
  rfl

/-- Hom 2-morphism action of the identity graph map matches the graph identity. -/
@[simp]
public theorem functorGraphHom_id_hom_map₂ {a b : AsTricategory C}
    {f g : C.One a b} {α β : C.Two f g} (Γ : C.Three α β) :
    ((functorGraphHom (StrictThreeFunctor.id C)).homPf a b).map₂ Γ =
      ((Tricategory.GraphHom.id).homPf a b).map₂ Γ :=
  rfl

/-- Object action of the composite hom pseudofunctor matches the composite action. -/
@[simp]
public theorem homPseudofunctor_comp_obj (a b : C.Obj) (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).obj f =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).obj f :=
  rfl

/-- 1-morphism action of the composite hom pseudofunctor matches the composite. -/
@[simp]
public theorem homPseudofunctor_comp_map {a b : C.Obj} {f g : C.One a b}
    (α : C.Two f g) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).map α =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).map α :=
  rfl

/-- 2-morphism action of the composite hom pseudofunctor matches the composite. -/
@[simp]
public theorem homPseudofunctor_comp_map₂ {a b : C.Obj} {f g : C.One a b}
    {α β : C.Two f g} (Γ : C.Three α β) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).map₂ Γ =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).map₂ Γ :=
  rfl

/-- Unit constraint of the composite hom pseudofunctor agrees with the composite
pseudofunctor unit constraint. -/
public theorem homPseudofunctor_comp_mapId (a b : C.Obj) (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).mapId f =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).mapId f := by
  set_option backward.isDefEq.respectTransparency false in
    have hcomp : ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).IsStrict :=
      Pseudofunctor.IsStrict.comp _ _ (homPseudofunctor_isStrict F)
        (homPseudofunctor_isStrict G)
    rw [(homPseudofunctor_isStrict (F.comp G)).mapId_eq, hcomp.mapId_eq]

/-- Composition constraint of the composite hom pseudofunctor agrees with the
composite pseudofunctor composition constraint. -/
public theorem homPseudofunctor_comp_mapComp (a b : C.Obj)
    {f g h : C.One a b} (α : C.Two f g) (β : C.Two g h) :
    (homPseudofunctor (a := a) (b := b) (F.comp G)).mapComp α β =
      ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).mapComp α β := by
  set_option backward.isDefEq.respectTransparency false in
    have hcomp : ((homPseudofunctor (a := a) (b := b) F).comp
        (homPseudofunctor (a := F.mapObj a) (b := F.mapObj b) G)).IsStrict :=
      Pseudofunctor.IsStrict.comp _ _ (homPseudofunctor_isStrict F)
        (homPseudofunctor_isStrict G)
    rw [(homPseudofunctor_isStrict (F.comp G)).mapComp_eq, hcomp.mapComp_eq]

/-- Object action of the composite graph map matches the graph composite. -/
@[simp]
public theorem functorGraphHom_comp_obj (a : AsTricategory C) :
    (functorGraphHom (F.comp G)).obj a =
      ((functorGraphHom F).comp (functorGraphHom G)).obj a :=
  rfl

/-- Hom object action of the composite graph map matches the graph composite. -/
@[simp]
public theorem functorGraphHom_comp_hom_obj (a b : AsTricategory C)
    (f : C.One a b) :
    ((functorGraphHom (F.comp G)).homPf a b).obj f =
      (((functorGraphHom F).comp (functorGraphHom G)).homPf a b).obj f :=
  rfl

/-- Hom 1-morphism action of the composite graph map matches the graph composite. -/
@[simp]
public theorem functorGraphHom_comp_hom_map {a b : AsTricategory C}
    {f g : C.One a b} (α : C.Two f g) :
    ((functorGraphHom (F.comp G)).homPf a b).map α =
      (((functorGraphHom F).comp (functorGraphHom G)).homPf a b).map α :=
  rfl

/-- Hom 2-morphism action of the composite graph map matches the graph composite. -/
@[simp]
public theorem functorGraphHom_comp_hom_map₂ {a b : AsTricategory C}
    {f g : C.One a b} {α β : C.Two f g} (Γ : C.Three α β) :
    ((functorGraphHom (F.comp G)).homPf a b).map₂ Γ =
      (((functorGraphHom F).comp (functorGraphHom G)).homPf a b).map₂ Γ :=
  rfl

end StrictThreeCategory
end CategoryTheory
