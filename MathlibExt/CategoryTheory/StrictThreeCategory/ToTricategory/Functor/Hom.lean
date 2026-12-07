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

public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Struct
public import MathlibExt.CategoryTheory.Tricategory.Morphism.GraphHom
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Strict

/-!
# Strict 3-functor action on hom-bicategories (X5 hom layer)

For `F : StrictThreeFunctor C D`, this layer provides the dependency-ready
hom-level part of the strict-to-weak conversion:

* `homPseudofunctor F : (C.One a b) ⥤ᵖ (D.One (F.mapObj a) (F.mapObj b))`
  with objects by `F.mapOne`, 1-morphisms by `F.mapTwo`, 2-morphisms by
  `F.mapThree`, unit constraint `eqToIso (F.mapIdTwo _)` and composition
  constraint `eqToIso (F.mapCompTwoOne _ _)`, proved strict;
* `functorGraphHom F : Tricategory.GraphHom (AsTricategory C) (AsTricategory D)`
  with object map `F.mapObj` and hom pseudofunctors above.

All pseudofunctor coherences are discharged from the strict-functor
preservation fields `mapIdThree`, `mapCompThreeTwo`, `mapCompThreeOne` and the
explicit `castThree`/`eqToHom` bridges. No `TricategoryData`, modifications,
`chi`, `iota`, `omega`, `gamma`, `delta`, or triequivalence claim appears here.

Nonclaim: full trihomomorphism coherence (associator/unit comparisons and
`TricategoryData` compatibility) belongs to later files.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

open Bicategory

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

variable {C : StrictThreeCategory.{u₁, v₁, w₁, x₁}}
  {D : StrictThreeCategory.{u₂, v₂, w₂, x₂}}
  (F : StrictThreeFunctor C D)

/-- A strict 3-functor sends `eqToHom` 3-cells to `eqToHom`. -/
private theorem mapThree_eqToHom {a b : C.Obj} {f g : C.One a b}
    {α β : C.Two f g} (h : α = β) :
    F.mapThree (eqToHom h) = eqToHom (congrArg F.mapTwo h) := by
  cases h
  exact F.mapIdThree

/-- Left whiskering of `eqToHom` in the target hom-bicategory is `eqToHom`. -/
private theorem target_whiskerLeft_eqToHom {a b : C.Obj}
    {X Y Z : D.One (F.mapObj a) (F.mapObj b)}
    (ε : D.Two X Y) {β β' : D.Two Y Z} (k : β = β') :
    D.compThreeOne (D.idThree ε) (eqToHom k)
      = eqToHom (congrArg (D.compTwoOne ε ·) k) := by
  cases k
  exact D.threeOneId _ _

/-- Right whiskering of `eqToHom` in the target hom-bicategory is `eqToHom`. -/
private theorem target_whiskerRight_eqToHom {a b : C.Obj}
    {X Y Z : D.One (F.mapObj a) (F.mapObj b)}
    {α α' : D.Two X Y} (k : α = α') (ε : D.Two Y Z) :
    D.compThreeOne (eqToHom k) (D.idThree ε)
      = eqToHom (congrArg (fun p => D.compTwoOne p ε) k) := by
  cases k
  exact D.threeOneId _ _

/-- Hom-level pseudofunctor induced by a strict 3-functor.

Objects map by `F.mapOne`, 1-morphisms by `F.mapTwo`, 2-morphisms by
`F.mapThree`. Unit and composition constraints are equality-induced from
`F.mapIdTwo` and `F.mapCompTwoOne`; whisker and associator/unitor coherences
follow from `F.mapIdThree`, `F.mapCompThreeTwo`, `F.mapCompThreeOne` and the
`castThree`/`eqToHom` bridges. -/
public def homPseudofunctor {a b : C.Obj} :
    (C.One a b) ⥤ᵖ (D.One (F.mapObj a) (F.mapObj b)) where
  obj f := F.mapOne f
  map α := F.mapTwo α
  map₂ Γ := F.mapThree Γ
  map₂_id := fun α => F.mapIdThree
  map₂_comp := fun Γ Δ => F.mapCompThreeTwo Γ Δ
  mapId f := eqToIso (F.mapIdTwo f)
  mapComp α β := eqToIso (F.mapCompTwoOne α β)
  map₂_whisker_left := fun {X Y Z} ε {β γ} η => by
    change F.mapThree (C.compThreeOne (C.idThree ε) η)
      = (eqToHom (F.mapCompTwoOne ε β) ≫
          D.compThreeOne (D.idThree (F.mapTwo ε)) (F.mapThree η) ≫
          eqToHom (F.mapCompTwoOne ε γ).symm)
    have hPres := F.mapCompThreeOne (C.idThree ε) η
    rw [F.mapIdThree] at hPres
    rw [hPres, D.castThree_eqToHom]
  map₂_whisker_right := fun {X Y Z} {α β} η ε => by
    change F.mapThree (C.compThreeOne η (C.idThree ε))
      = (eqToHom (F.mapCompTwoOne α ε) ≫
          D.compThreeOne (F.mapThree η) (D.idThree (F.mapTwo ε)) ≫
          eqToHom (F.mapCompTwoOne β ε).symm)
    have hPres := F.mapCompThreeOne η (C.idThree ε)
    rw [F.mapIdThree] at hPres
    rw [hPres, D.castThree_eqToHom]
  map₂_associator := fun α β γ => by
    change F.mapThree (eqToHom (C.twoOneAssoc α β γ))
      = (eqToHom (F.mapCompTwoOne (C.compTwoOne α β) γ) ≫
          D.compThreeOne (eqToHom (F.mapCompTwoOne α β))
            (D.idThree (F.mapTwo γ)) ≫
          eqToHom (D.twoOneAssoc (F.mapTwo α) (F.mapTwo β) (F.mapTwo γ)) ≫
          D.compThreeOne (D.idThree (F.mapTwo α))
            (eqToHom (F.mapCompTwoOne β γ).symm) ≫
          eqToHom (F.mapCompTwoOne α (C.compTwoOne β γ)).symm)
    rw [mapThree_eqToHom F (C.twoOneAssoc α β γ),
      target_whiskerRight_eqToHom F (F.mapCompTwoOne α β) (F.mapTwo γ),
      target_whiskerLeft_eqToHom F (F.mapTwo α) (F.mapCompTwoOne β γ).symm]
    simp only [eqToHom_trans]
  map₂_left_unitor := fun α => by
    change F.mapThree (eqToHom (C.twoOneIdLeft α))
      = (eqToHom (F.mapCompTwoOne (C.idTwo _) α) ≫
          D.compThreeOne (eqToHom (F.mapIdTwo _))
            (D.idThree (F.mapTwo α)) ≫
          eqToHom (D.twoOneIdLeft (F.mapTwo α)))
    rw [mapThree_eqToHom F (C.twoOneIdLeft α),
      target_whiskerRight_eqToHom F (F.mapIdTwo _) (F.mapTwo α)]
    simp only [eqToHom_trans]
  map₂_right_unitor := fun α => by
    change F.mapThree (eqToHom (C.twoOneIdRight α))
      = (eqToHom (F.mapCompTwoOne α (C.idTwo _)) ≫
          D.compThreeOne (D.idThree (F.mapTwo α))
            (eqToHom (F.mapIdTwo _)) ≫
          eqToHom (D.twoOneIdRight (F.mapTwo α)))
    rw [mapThree_eqToHom F (C.twoOneIdRight α),
      target_whiskerLeft_eqToHom F (F.mapTwo α) (F.mapIdTwo _)]
    simp only [eqToHom_trans]

/-- The hom pseudofunctor is strict: identities and composition are preserved
on the nose and the constraints are the corresponding `eqToIso`s. -/
public theorem homPseudofunctor_isStrict {a b : C.Obj} :
    (homPseudofunctor (a := a) (b := b) F).IsStrict where
  map_id := fun f => F.mapIdTwo f
  mapId_eq := fun _ => rfl
  map_comp := fun α β => F.mapCompTwoOne α β
  mapComp_eq := fun _ _ => rfl

/-- 1-cell action of the hom pseudofunctor. -/
@[simp]
public theorem homPseudofunctor_obj {a b : C.Obj} (f : C.One a b) :
    (homPseudofunctor (a := a) (b := b) F).obj f = F.mapOne f :=
  rfl

/-- 2-cell action of the hom pseudofunctor. -/
@[simp]
public theorem homPseudofunctor_map {a b : C.Obj} {f g : C.One a b}
    (α : C.Two f g) :
    (homPseudofunctor (a := a) (b := b) F).map α = F.mapTwo α :=
  rfl

/-- 3-cell action of the hom pseudofunctor. -/
@[simp]
public theorem homPseudofunctor_map₂ {a b : C.Obj} {f g : C.One a b}
    {α β : C.Two f g} (Γ : C.Three α β) :
    (homPseudofunctor (a := a) (b := b) F).map₂ Γ = F.mapThree Γ :=
  rfl

/-- Bicategory-enriched graph map induced by a strict 3-functor.

Object map is `F.mapObj`; hom action is `homPseudofunctor F`. This records only
the `GraphHom` layer (object map plus hom pseudofunctors) and no
trihomomorphism comparison cells. -/
public def functorGraphHom :
    Tricategory.GraphHom (AsTricategory C) (AsTricategory D) where
  obj a := F.mapObj a
  homPf a b := homPseudofunctor (a := a) (b := b) F

/-- Object action of the induced graph map. -/
@[simp]
public theorem functorGraphHom_obj (x : C.Obj) :
    (functorGraphHom F).obj x = F.mapObj x :=
  rfl

/-- Hom pseudofunctor projection of the induced graph map. -/
@[simp]
public theorem functorGraphHom_homPf (x y : C.Obj) :
    (functorGraphHom F).homPf x y
      = homPseudofunctor (a := x) (b := y) F :=
  rfl

/-- Hom-level strictness of the induced graph map. -/
public theorem functorGraphHom_homStrict (x y : AsTricategory C) :
    ((functorGraphHom F).homPf x y).IsStrict := by
  have h : (functorGraphHom F).homPf x y
      = homPseudofunctor (a := x) (b := y) F :=
    rfl
  rw [h]
  exact homPseudofunctor_isStrict F

/-- Identity 1-cells are preserved on the nose at the graph-map layer. -/
public theorem functorGraphHom_mapIdOne (x : C.Obj) :
    F.mapOne (C.idOne x) = D.idOne (F.mapObj x) :=
  F.mapIdOne x

/-- 0-composition of 1-cells is preserved on the nose at the graph-map layer. -/
public theorem functorGraphHom_mapCompOne {x y z : C.Obj}
    (f : C.One x y) (g : C.One y z) :
    F.mapOne (C.compOne f g) = D.compOne (F.mapOne f) (F.mapOne g) :=
  F.mapCompOne f g

/-- Identity 2-cells are preserved on the nose at the hom layer. -/
public theorem functorGraphHom_mapIdTwo {x y : C.Obj} {f : C.One x y} :
    F.mapTwo (C.idTwo f) = D.idTwo (F.mapOne f) :=
  F.mapIdTwo f

/-- Vertical composition of 2-cells is preserved on the nose at the hom layer. -/
public theorem functorGraphHom_mapCompTwoOne {x y : C.Obj} {f g h : C.One x y}
    (α : C.Two f g) (β : C.Two g h) :
    F.mapTwo (C.compTwoOne α β)
      = D.compTwoOne (F.mapTwo α) (F.mapTwo β) :=
  F.mapCompTwoOne α β

end StrictThreeCategory
end CategoryTheory
