/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Icon
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Original fixed-object icons as strong transformations

The actual Hom natural isomorphisms and their proved unit/composition
squares determine a Mathlib strong transformation. Its normalized object
components are the original identity one-cells; its naturality includes
the original left and right unitors. The original pseudofunctors, including
all specified comparison data, are retained by equality of whole records.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ v₁ v₂ w₁ w₂
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Pseudofunctor
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The same actual pseudofunctor written with the fixed original object function. -/
def WithObjects.onObjects {o : B → C} (F : WithObjects o) : Pseudofunctor B C where
  obj := o
  map {a b} := (F.homFunctor a b).obj
  map₂ {a b} := (F.homFunctor a b).map
  map₂_id {a b} := (F.homFunctor a b).map_id
  map₂_comp {a b} := (F.homFunctor a b).map_comp
  mapId := F.unit
  mapComp := F.compositor
  map₂_whisker_left := by
    rcases F with ⟨F,hF⟩
    cases hF
    exact F.map₂_whisker_left
  map₂_whisker_right := by
    rcases F with ⟨F,hF⟩
    cases hF
    exact F.map₂_whisker_right
  map₂_associator := by
    rcases F with ⟨F,hF⟩
    cases hF
    exact F.map₂_associator
  map₂_left_unitor := by
    rcases F with ⟨F,hF⟩
    cases hF
    exact F.map₂_left_unitor
  map₂_right_unitor := by
    rcases F with ⟨F,hF⟩
    cases hF
    exact F.map₂_right_unitor

/-- Rewriting the fixed objects preserves the complete original pseudofunctor record. -/
theorem WithObjects.onObjects_eq {o : B → C} (F : WithObjects o) :
    F.onObjects = F.functor := by
  rcases F with ⟨F,hF⟩
  cases hF
  rfl

namespace Icon
variable {o : B → C} {F G : WithObjects o} (α : Icon F G)

/-- A genuine icon gives a strong transformation with literal original identity components. -/
def normalizedStrong : StrongTrans F.onObjects G.onObjects where
  app a := 𝟙 (o a)
  naturality {a b} f :=
    (ρ_ ((F.homFunctor a b).obj f)) ≪≫ (α.homIso a b).app f ≪≫
      (λ_ ((G.homFunctor a b).obj f)).symm
  naturality_naturality {a b f g} η := by
    have hn := (α.homIso a b).hom.naturality η
    change (F.homFunctor a b).map η ▷ 𝟙 (o b) ≫
      ((ρ_ ((F.homFunctor a b).obj g)).hom ≫ (α.homIso a b).hom.app g ≫
        (λ_ ((G.homFunctor a b).obj g)).inv) =
      ((ρ_ ((F.homFunctor a b).obj f)).hom ≫ (α.homIso a b).hom.app f ≫
        (λ_ ((G.homFunctor a b).obj f)).inv) ≫ 𝟙 (o a) ◁ (G.homFunctor a b).map η
    simp only [Category.assoc]
    cat_disch
  naturality_id a := by
    have hu := α.unit a
    have hu' : (α.homIso a a).hom.app (𝟙 a) ≫ (G.unit a).hom ≫
        (ρ_ (𝟙 (o a))).inv = (F.unit a).hom ≫ (ρ_ (𝟙 (o a))).inv := by
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ (ρ_ (𝟙 (o a))).inv) hu
    change ((ρ_ ((F.homFunctor a a).obj (𝟙 a))).hom ≫
      (α.homIso a a).hom.app (𝟙 a) ≫ (λ_ ((G.homFunctor a a).obj (𝟙 a))).inv) ≫
      𝟙 (o a) ◁ (G.unit a).hom =
      (F.unit a).hom ▷ 𝟙 (o a) ≫ (λ_ (𝟙 (o a))).hom ≫ (ρ_ (𝟙 (o a))).inv
    simp only [Category.assoc]
    cat_disch
  naturality_comp {a b c} f g := by
    have hc := α.composition f g
    have hx := Bicategory.whisker_exchange ((α.homIso a b).hom.app f) ((α.homIso b c).hom.app g)
    have hc' : (α.homIso a c).hom.app (f ≫ g) ≫ (G.compositor f g).hom =
        (F.compositor f g).hom ≫ (F.homFunctor a b).obj f ◁ (α.homIso b c).hom.app g ≫
          (α.homIso a b).hom.app f ▷ (G.homFunctor b c).obj g :=
      hc.trans (congrArg (fun t => (F.compositor f g).hom ≫ t) hx.symm)
    have hc'' : (α.homIso a c).hom.app (f ≫ g) ≫ (G.compositor f g).hom ≫
        (λ_ ((G.homFunctor a b).obj f ≫ (G.homFunctor b c).obj g)).inv =
        (F.compositor f g).hom ≫ (F.homFunctor a b).obj f ◁ (α.homIso b c).hom.app g ≫
          (α.homIso a b).hom.app f ▷ (G.homFunctor b c).obj g ≫
            (λ_ ((G.homFunctor a b).obj f ≫ (G.homFunctor b c).obj g)).inv := by
      simpa only [Category.assoc] using congrArg (fun t => t ≫
        (λ_ ((G.homFunctor a b).obj f ≫ (G.homFunctor b c).obj g)).inv) hc'
    change ((ρ_ ((F.homFunctor a c).obj (f ≫ g))).hom ≫
      (α.homIso a c).hom.app (f ≫ g) ≫ (λ_ ((G.homFunctor a c).obj (f ≫ g))).inv) ≫
      𝟙 (o a) ◁ (G.compositor f g).hom =
      (F.compositor f g).hom ▷ 𝟙 (o c) ≫
      (α_ ((F.homFunctor a b).obj f) ((F.homFunctor b c).obj g) (𝟙 (o c))).hom ≫
      (F.homFunctor a b).obj f ◁
        ((ρ_ ((F.homFunctor b c).obj g)).hom ≫ (α.homIso b c).hom.app g ≫
          (λ_ ((G.homFunctor b c).obj g)).inv) ≫
      (α_ ((F.homFunctor a b).obj f) (𝟙 (o b)) ((G.homFunctor b c).obj g)).inv ≫
      ((ρ_ ((F.homFunctor a b).obj f)).hom ≫ (α.homIso a b).hom.app f ≫
        (λ_ ((G.homFunctor a b).obj f)).inv) ▷ (G.homFunctor b c).obj g ≫
      (α_ (𝟙 (o a)) ((G.homFunctor a b).obj f) ((G.homFunctor b c).obj g)).hom
    simp only [Category.assoc]
    cat_disch

/-- The normalized strong transformation keeps the original identity one-cell at every object. -/
theorem normalizedStrong_app (a : B) : (normalizedStrong α).app a = 𝟙 (o a) := rfl

/-- Its naturality is the original Hom comparison with the original two unitors. -/
theorem normalizedStrong_naturality {a b : B} (f : a ⟶ b) :
    (normalizedStrong α).naturality f =
      (ρ_ ((F.homFunctor a b).obj f)) ≪≫ (α.homIso a b).app f ≪≫
        (λ_ ((G.homFunctor a b).obj f)).symm := rfl

/-- The same strong transformation has the two original actual pseudofunctors as source and
target. -/
def toStrongTrans : StrongTrans F.functor G.functor := by
  simpa only [WithObjects.onObjects_eq] using normalizedStrong α

end Icon
end CategoryTheory.Pseudofunctor
