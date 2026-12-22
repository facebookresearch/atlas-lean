/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Icons between pseudofunctors with a fixed object function

The common object function is indexed explicitly. Each Hom-category
comparison is an actual natural Iso on the original one-morphisms.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ v₁ v₂ w₁ w₂
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Pseudofunctor
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor together with its equality to a specified object function. -/
structure WithObjects (o : B → C) where
  /-- The actual pseudofunctor, including its checked coherence equations. -/
  functor : Pseudofunctor B C
  /-- The actual object function agrees with the fixed original function. -/
  obj_eq : functor.obj = o

/-- Its Hom functor, transported only along the actual equality of object functions. -/
def WithObjects.homFunctor {o : B → C} (F : WithObjects o) (a b : B) :
    (a ⟶ b) ⥤ (o a ⟶ o b) := by
  rcases F with ⟨F,hF⟩
  cases hF
  exact F.mapFunctor a b

/-- Its actual identity comparison at the fixed original object. -/
def WithObjects.unit {o : B → C} (F : WithObjects o) (a : B) :
    (F.homFunctor a a).obj (𝟙 a) ≅ 𝟙 (o a) := by
  rcases F with ⟨F,hF⟩
  cases hF
  exact F.mapId a

/-- Its actual binary compositor at the fixed original objects. -/
def WithObjects.compositor {o : B → C} (F : WithObjects o) {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (F.homFunctor a c).obj (f ≫ g) ≅
      (F.homFunctor a b).obj f ≫ (F.homFunctor b c).obj g := by
  rcases F with ⟨F,hF⟩
  cases hF
  exact F.mapComp f g

/-- An invertible identity-component comparison of two actual pseudofunctors with fixed objects. -/
structure Icon {o : B → C} (F G : WithObjects o) where
  /-- The actual natural Iso on every original Hom category. -/
  homIso : ∀ a b : B, F.homFunctor a b ≅ G.homFunctor a b
  /-- Its original identity component is compatible with the specified unit maps. -/
  unit : ∀ a : B, (homIso a a).hom.app (𝟙 a) ≫ (G.unit a).hom = (F.unit a).hom
  /-- Its original binary component commutes with both specified compositors. -/
  composition : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    (homIso a c).hom.app (f ≫ g) ≫ (G.compositor f g).hom =
      (F.compositor f g).hom ≫ (homIso a b).hom.app f ▷ (F.homFunctor b c).obj g ≫
        (G.homFunctor a b).obj f ◁ (homIso b c).hom.app g

namespace Icon

/-- The identity icon keeps every original one-morphism and two-cell. -/
def refl {o : B → C} (F : WithObjects o) : Icon F F where
  homIso a b := Iso.refl (F.homFunctor a b)
  unit a := Category.id_comp _
  composition f g := by
    simp only [Iso.refl_hom, NatTrans.id_app, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]

/-- Vertical composition pastes actual Hom-category isomorphisms. -/
def comp {o : B → C} {F G H : WithObjects o} (α : Icon F G) (β : Icon G H) : Icon F H where
  homIso a b := α.homIso a b ≪≫ β.homIso a b
  unit a := by
    simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rw [β.unit, α.unit]
  composition {a b c} f g := by
    simp only [Iso.trans_hom, NatTrans.comp_app]
    rw [Category.assoc, β.composition, ← Category.assoc, α.composition]
    simp only [Category.assoc, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    have hx := Bicategory.whisker_exchange ((β.homIso a b).hom.app f) ((α.homIso b c).hom.app g)
    simpa only [Category.assoc] using congrArg
      (fun k => (F.compositor f g).hom ≫
        (α.homIso a b).hom.app f ▷ (F.homFunctor b c).obj g ≫ k ≫
        (H.homFunctor a b).obj f ◁ (β.homIso b c).hom.app g) hx

/-- An icon is determined by its actual natural Hom-category comparison Isos. -/
theorem ext {o : B → C} {F G : WithObjects o} (α β : Icon F G)
    (h : ∀ a b : B, α.homIso a b = β.homIso a b) : α = β := by
  cases α
  cases β
  congr
  funext a b
  exact h a b

/-- Identity icons are neutral for vertical composition. -/
theorem refl_comp {o : B → C} {F G : WithObjects o} (α : Icon F G) : comp (refl F) α = α := by
  apply ext
  intro a b
  exact Iso.refl_trans _

/-- Vertical composition with the target identity icon keeps the same original Hom map. -/
theorem comp_refl {o : B → C} {F G : WithObjects o} (α : Icon F G) : comp α (refl G) = α := by
  apply ext
  intro a b
  exact Iso.trans_refl _

/-- Pasting actual icon Hom isomorphisms is associative. -/
theorem comp_assoc {o : B → C} {F G H K : WithObjects o}
    (α : Icon F G) (β : Icon G H) (γ : Icon H K) : comp (comp α β) γ = comp α (comp β γ) := by
  apply ext
  intro a b
  exact Iso.trans_assoc _ _ _

/-- The inverse icon retains the original inverse two-cell comparison on each Hom category. -/
def symm {o : B → C} {F G : WithObjects o} (α : Icon F G) : Icon G F where
  homIso a b := (α.homIso a b).symm
  unit a := by
    apply (cancel_epi ((α.homIso a a).hom.app (𝟙 a))).mp
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app_assoc] using (α.unit a).symm
  composition {a b c} f g := by
    apply (cancel_epi ((α.homIso a c).hom.app (f ≫ g))).mp
    simp only [Iso.symm_hom]
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    have hcomp := congrArg
      (fun q => q ≫ (α.homIso a b).inv.app f ▷ (G.homFunctor b c).obj g ≫
        (F.homFunctor a b).obj f ◁ (α.homIso b c).inv.app g) (α.composition f g)
    simp only [Category.assoc] at hcomp
    rw [hcomp]
    have hx := Bicategory.whisker_exchange ((α.homIso a b).inv.app f) ((α.homIso b c).hom.app g)
    have hlast : (α.homIso a b).hom.app f ▷ (F.homFunctor b c).obj g ≫
        (G.homFunctor a b).obj f ◁ (α.homIso b c).hom.app g ≫
        (α.homIso a b).inv.app f ▷ (G.homFunctor b c).obj g ≫
        (F.homFunctor a b).obj f ◁ (α.homIso b c).inv.app g = 𝟙 _ := by
      rw [← Category.assoc ((G.homFunctor a b).obj f ◁ (α.homIso b c).hom.app g)
        ((α.homIso a b).inv.app f ▷ (G.homFunctor b c).obj g)]
      rw [hx]
      simp only [Category.assoc, ← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp,
        Iso.hom_inv_id_app, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.comp_id]
    simpa only [Category.assoc, Category.comp_id] using congrArg
      (fun h => (F.compositor f g).hom ≫ h) hlast.symm

/-- An icon followed by its actual inverse is the original identity comparison. -/
theorem comp_symm {o : B → C} {F G : WithObjects o} (α : Icon F G) : comp α α.symm = refl F := by
  apply ext
  intro a b
  apply Iso.ext
  exact (α.homIso a b).hom_inv_id

/-- Reversing an icon and then applying it gives the original target identity comparison. -/
theorem symm_comp {o : B → C} {F G : WithObjects o} (α : Icon F G) : comp α.symm α = refl G := by
  apply ext
  intro a b
  apply Iso.ext
  exact (α.homIso a b).inv_hom_id

/-- The inverse of a pasted icon reverses the two original Hom-category comparisons. -/
theorem symm_comp_reverse {o : B → C} {F G H : WithObjects o} (α : Icon F G) (β : Icon G H) :
    (comp α β).symm = comp β.symm α.symm := by
  apply ext
  intro a b
  rfl

end Icon

/-- Actual invertible icons form a groupoid for every fixed original object function. -/
instance withObjectsGroupoid (o : B → C) : Groupoid (WithObjects o) where
  Hom F G := Icon F G
  id F := Icon.refl F
  comp α β := Icon.comp α β
  id_comp := Icon.refl_comp
  comp_id := Icon.comp_refl
  assoc := Icon.comp_assoc
  inv α := Icon.symm α
  inv_comp := Icon.symm_comp
  comp_inv := Icon.comp_symm



end CategoryTheory.Pseudofunctor
