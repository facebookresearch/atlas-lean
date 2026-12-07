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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrongTrans
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Whole transformation coherence of the original product sections

The existing sectLStrongTrans and sectRStrongTrans remain the object
assignments. Their original product components extend to hom functors.
Composition and identity comparison modifications use the actual section
pseudofunctor constraints, including the right/left identity-unitors.
No product section, strong transformation or whiskering implementation is
replaced. These are the component actions used in Gurski Theorem 7.1.1.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Prod

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- A 2-cell of the fixed right object induces the original whole section modification. -/
def sectLStrongTransMap {c d : C} {m n : c ⟶ d} (sigma : m ⟶ n) :
    sectLStrongTrans (B := B) m ⟶ sectLStrongTrans (B := B) n where
  as.app x := (𝟙 (𝟙 x), sigma)
  as.naturality {x y} u := by
    apply Prod.ext
    · change u ◁ 𝟙 (𝟙 y) ≫ ((ρ_ u).hom ≫ (λ_ u).inv) =
        ((ρ_ u).hom ≫ (λ_ u).inv) ≫ 𝟙 (𝟙 x) ▷ u
      bicategory
    · change (𝟙 c ◁ sigma) ≫ ((λ_ n).hom ≫ (ρ_ n).inv) =
        ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (sigma ▷ 𝟙 d)
      bicategory

/-- The whole section modification keeps the actual 2-cell component. -/
theorem sectLStrongTransMap_app {c d : C} {m n : c ⟶ d} (sigma : m ⟶ n) (x : B) :
    (sectLStrongTransMap sigma).as.app x = (𝟙 (𝟙 x), sigma) := rfl

/-- The original section assignment preserves identity 2-cells. -/
theorem sectLStrongTransMap_id {c d : C} (m : c ⟶ d) :
    sectLStrongTransMap (B := B) (𝟙 m) = 𝟙 (sectLStrongTrans m) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  rfl

/-- The original section assignment preserves vertical composition of 2-cells. -/
theorem sectLStrongTransMap_comp {c d : C} {m n p : c ⟶ d}
    (sigma : m ⟶ n) (tau : n ⟶ p) :
    sectLStrongTransMap (B := B) (sigma ≫ tau) =
      sectLStrongTransMap sigma ≫ sectLStrongTransMap tau := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  apply Prod.ext
  · exact (Category.id_comp (𝟙 (𝟙 x))).symm
  · rfl

/-- Varying the fixed right object uses the existing section on every original cell. -/
def sectLStrongTransFunctor (c d : C) :
    (c ⟶ d) ⥤ ((sectL B c).toPseudofunctor ⟶ (sectL B d).toPseudofunctor) where
  obj m := sectLStrongTrans m
  map sigma := sectLStrongTransMap sigma
  map_id m := sectLStrongTransMap_id m
  map_comp sigma tau := sectLStrongTransMap_comp sigma tau

/-- The whole right-fixed section compositor uses the original other-axis right unitor. -/
def sectLStrongTransComp {c d e : C} (m : c ⟶ d) (n : d ⟶ e) :
    sectLStrongTrans (B := B) (m ≫ n) ≅ sectLStrongTrans m ≫ sectLStrongTrans n :=
  Pseudofunctor.StrongTrans.isoMk
    (fun x => (ρ_ (𝟙 x)).symm.prod (Iso.refl (m ≫ n)))
    (fun {x y} u => by
      apply Prod.ext
      · change u ◁ (ρ_ (𝟙 y)).inv ≫
          ((α_ u (𝟙 y) (𝟙 y)).inv ≫
            ((ρ_ u).hom ≫ (λ_ u).inv) ▷ 𝟙 y ≫
            (α_ (𝟙 x) u (𝟙 y)).hom ≫
            𝟙 x ◁ ((ρ_ u).hom ≫ (λ_ u).inv) ≫
            (α_ (𝟙 x) (𝟙 x) u).inv) =
          ((ρ_ u).hom ≫ (λ_ u).inv) ≫ (ρ_ (𝟙 x)).inv ▷ u
        bicategory
      · change (𝟙 c ◁ 𝟙 (m ≫ n)) ≫
          ((α_ (𝟙 c) m n).inv ≫
            ((λ_ m).hom ≫ (ρ_ m).inv) ▷ n ≫
            (α_ m (𝟙 d) n).hom ≫
            m ◁ ((λ_ n).hom ≫ (ρ_ n).inv) ≫
            (α_ m n (𝟙 e)).inv) =
          ((λ_ (m ≫ n)).hom ≫ (ρ_ (m ≫ n)).inv) ≫
            (𝟙 (m ≫ n) ▷ 𝟙 e)
        bicategory)

/-- The full compositor's forward component is the actual product-section constraint. -/
theorem sectLStrongTransComp_hom_app {c d e : C} (m : c ⟶ d) (n : d ⟶ e) (x : B) :
    (sectLStrongTransComp m n).hom.as.app x = ((ρ_ (𝟙 x)).inv, 𝟙 (m ≫ n)) := rfl

/-- Its given inverse component is retained literally. -/
theorem sectLStrongTransComp_inv_app {c d e : C} (m : c ⟶ d) (n : d ⟶ e) (x : B) :
    (sectLStrongTransComp m n).inv.as.app x = ((ρ_ (𝟙 x)).hom, 𝟙 (m ≫ n)) := rfl

/-- The entire section identity comparison retains both original identity components. -/
def sectLStrongTransId (c : C) :
    sectLStrongTrans (B := B) (𝟙 c) ≅ 𝟙 (sectL B c).toPseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk (fun x => Iso.refl (𝟙 x, 𝟙 c))
    (fun {x y} u => by
      apply Prod.ext
      · change (u ◁ 𝟙 (𝟙 y)) ≫ ((ρ_ u).hom ≫ (λ_ u).inv) =
          ((ρ_ u).hom ≫ (λ_ u).inv) ≫ (𝟙 (𝟙 x) ▷ u)
        bicategory
      · change (𝟙 c ◁ 𝟙 (𝟙 c)) ≫ ((ρ_ (𝟙 c)).hom ≫ (λ_ (𝟙 c)).inv) =
          ((λ_ (𝟙 c)).hom ≫ (ρ_ (𝟙 c)).inv) ≫ (𝟙 (𝟙 c) ▷ 𝟙 c)
        bicategory)

/-- The forward whole section-identity comparison has its original identity components. -/
theorem sectLStrongTransId_hom_app (c : C) (x : B) :
    (sectLStrongTransId c).hom.as.app x = (𝟙 (𝟙 x), 𝟙 (𝟙 c)) := rfl

/-- The inverse whole section-identity comparison has the same identity components. -/
theorem sectLStrongTransId_inv_app (c : C) (x : B) :
    (sectLStrongTransId c).inv.as.app x = (𝟙 (𝟙 x), 𝟙 (𝟙 c)) := rfl

/-- A 2-cell of the fixed left object induces the original whole section modification. -/
def sectRStrongTransMap {b c : B} {m n : b ⟶ c} (sigma : m ⟶ n) :
    sectRStrongTrans (C := C) m ⟶ sectRStrongTrans (C := C) n where
  as.app y := (sigma, 𝟙 (𝟙 y))
  as.naturality {x y} u := by
    apply Prod.ext
    · change (𝟙 b ◁ sigma) ≫ ((λ_ n).hom ≫ (ρ_ n).inv) =
        ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (sigma ▷ 𝟙 c)
      bicategory
    · change (u ◁ 𝟙 (𝟙 y)) ≫ ((ρ_ u).hom ≫ (λ_ u).inv) =
        ((ρ_ u).hom ≫ (λ_ u).inv) ≫ (𝟙 (𝟙 x) ▷ u)
      bicategory

/-- The whole other section modification keeps the actual 2-cell component. -/
theorem sectRStrongTransMap_app {b c : B} {m n : b ⟶ c} (sigma : m ⟶ n) (y : C) :
    (sectRStrongTransMap sigma).as.app y = (sigma, 𝟙 (𝟙 y)) := rfl

/-- The original other section assignment preserves identity 2-cells. -/
theorem sectRStrongTransMap_id {b c : B} (m : b ⟶ c) :
    sectRStrongTransMap (C := C) (𝟙 m) = 𝟙 (sectRStrongTrans m) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro y
  rfl

/-- The original other section assignment preserves vertical composition of 2-cells. -/
theorem sectRStrongTransMap_comp {b c : B} {m n p : b ⟶ c}
    (sigma : m ⟶ n) (tau : n ⟶ p) :
    sectRStrongTransMap (C := C) (sigma ≫ tau) =
      sectRStrongTransMap sigma ≫ sectRStrongTransMap tau := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro y
  apply Prod.ext
  · rfl
  · exact (Category.id_comp (𝟙 (𝟙 y))).symm

/-- Varying the fixed left object uses the existing section on every original cell. -/
def sectRStrongTransFunctor (b c : B) :
    (b ⟶ c) ⥤ ((sectR b C).toPseudofunctor ⟶ (sectR c C).toPseudofunctor) where
  obj m := sectRStrongTrans m
  map sigma := sectRStrongTransMap sigma
  map_id m := sectRStrongTransMap_id m
  map_comp sigma tau := sectRStrongTransMap_comp sigma tau

/-- The whole left-fixed section compositor uses the original other-axis left unitor. -/
def sectRStrongTransComp {b c d : B} (m : b ⟶ c) (n : c ⟶ d) :
    sectRStrongTrans (C := C) (m ≫ n) ≅ sectRStrongTrans m ≫ sectRStrongTrans n :=
  Pseudofunctor.StrongTrans.isoMk
    (fun y => (Iso.refl (m ≫ n)).prod (λ_ (𝟙 y)).symm)
    (fun {x y} u => by
      apply Prod.ext
      · change (𝟙 b ◁ 𝟙 (m ≫ n)) ≫
          ((α_ (𝟙 b) m n).inv ≫
            ((λ_ m).hom ≫ (ρ_ m).inv) ▷ n ≫
            (α_ m (𝟙 c) n).hom ≫
            m ◁ ((λ_ n).hom ≫ (ρ_ n).inv) ≫
            (α_ m n (𝟙 d)).inv) =
          ((λ_ (m ≫ n)).hom ≫ (ρ_ (m ≫ n)).inv) ≫
            (𝟙 (m ≫ n) ▷ 𝟙 d)
        bicategory
      · change u ◁ (λ_ (𝟙 y)).inv ≫
          ((α_ u (𝟙 y) (𝟙 y)).inv ≫
            ((ρ_ u).hom ≫ (λ_ u).inv) ▷ 𝟙 y ≫
            (α_ (𝟙 x) u (𝟙 y)).hom ≫
            𝟙 x ◁ ((ρ_ u).hom ≫ (λ_ u).inv) ≫
            (α_ (𝟙 x) (𝟙 x) u).inv) =
          ((ρ_ u).hom ≫ (λ_ u).inv) ≫ (λ_ (𝟙 x)).inv ▷ u
        bicategory)

/-- The full other compositor's forward component is the actual section constraint. -/
theorem sectRStrongTransComp_hom_app {b c d : B} (m : b ⟶ c) (n : c ⟶ d) (y : C) :
    (sectRStrongTransComp m n).hom.as.app y = (𝟙 (m ≫ n), (λ_ (𝟙 y)).inv) := rfl

/-- Its given inverse component is retained literally. -/
theorem sectRStrongTransComp_inv_app {b c d : B} (m : b ⟶ c) (n : c ⟶ d) (y : C) :
    (sectRStrongTransComp m n).inv.as.app y = (𝟙 (m ≫ n), (λ_ (𝟙 y)).hom) := rfl

/-- The entire other section identity comparison retains both original identity components. -/
def sectRStrongTransId (b : B) :
    sectRStrongTrans (C := C) (𝟙 b) ≅ 𝟙 (sectR b C).toPseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk (fun y => Iso.refl (𝟙 b, 𝟙 y))
    (fun {x y} u => by
      apply Prod.ext
      · change (𝟙 b ◁ 𝟙 (𝟙 b)) ≫ ((ρ_ (𝟙 b)).hom ≫ (λ_ (𝟙 b)).inv) =
          ((λ_ (𝟙 b)).hom ≫ (ρ_ (𝟙 b)).inv) ≫ (𝟙 (𝟙 b) ▷ 𝟙 b)
        bicategory
      · change (u ◁ 𝟙 (𝟙 y)) ≫ ((ρ_ u).hom ≫ (λ_ u).inv) =
          ((ρ_ u).hom ≫ (λ_ u).inv) ≫ (𝟙 (𝟙 x) ▷ u)
        bicategory)

/-- The forward whole other-section identity comparison has original identity components. -/
theorem sectRStrongTransId_hom_app (b : B) (y : C) :
    (sectRStrongTransId b).hom.as.app y = (𝟙 (𝟙 b), 𝟙 (𝟙 y)) := rfl

/-- The inverse whole other-section identity comparison has the same identity components. -/
theorem sectRStrongTransId_inv_app (b : B) (y : C) :
    (sectRStrongTransId b).inv.as.app y = (𝟙 (𝟙 b), 𝟙 (𝟙 y)) := rfl

end CategoryTheory.Bicategory.Prod
