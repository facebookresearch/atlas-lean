/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrongTransFunctoriality
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The whole product-section pseudofunctors

Varying one component retains the original complete section pseudofunctors,
strong transformations, modification components, identity comparisons and
composition comparisons. All weak bicategories and their independent
universes remain arbitrary. The two constructions provide the whole action
families used by original modification squares.
-/

section

noncomputable section

namespace CategoryTheory.Bicategory.Prod

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uB vB wB uC vC wC

variable (B : Type uB) [Bicategory.{wB, vB} B]
  (C : Type uC) [Bicategory.{wC, vC} C]

/-- The complete original right-object section varies as a genuine pseudofunctor on all cells. -/
def sectLPseudofunctor : C ⥤ᵖ Pseudofunctor B (B × C) where
  obj c := (sectL B c).toPseudofunctor
  map m := sectLStrongTrans m
  map₂ sigma := sectLStrongTransMap sigma
  map₂_id m := sectLStrongTransMap_id m
  map₂_comp sigma tau := sectLStrongTransMap_comp sigma tau
  mapId c := sectLStrongTransId c
  mapComp m n := sectLStrongTransComp m n
  map₂_whisker_left {a b c} m {n p} sigma := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change 𝟙 (𝟙 x) =
        (ρ_ (𝟙 x)).inv ≫ 𝟙 x ◁ 𝟙 (𝟙 x) ≫ (ρ_ (𝟙 x)).hom
      bicategory
    · change m ◁ sigma =
        𝟙 (m ≫ n) ≫ m ◁ sigma ≫ 𝟙 (m ≫ p)
      simp only [Category.id_comp, Category.comp_id]
  map₂_whisker_right {a b c} {m n} sigma p := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change 𝟙 (𝟙 x) =
        (ρ_ (𝟙 x)).inv ≫ 𝟙 (𝟙 x) ▷ 𝟙 x ≫ (ρ_ (𝟙 x)).hom
      bicategory
    · change sigma ▷ p =
        𝟙 (m ≫ p) ≫ sigma ▷ p ≫ 𝟙 (n ≫ p)
      simp only [Category.id_comp, Category.comp_id]
  map₂_associator m n p := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change 𝟙 (𝟙 x) =
        (ρ_ (𝟙 x)).inv ≫ (ρ_ (𝟙 x)).inv ▷ 𝟙 x ≫
          (α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
          𝟙 x ◁ (ρ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).hom
      bicategory
    · change (α_ m n p).hom =
        𝟙 ((m ≫ n) ≫ p) ≫ 𝟙 (m ≫ n) ▷ p ≫
          (α_ m n p).hom ≫ m ◁ 𝟙 (n ≫ p) ≫ 𝟙 (m ≫ n ≫ p)
      simp only [Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight]
  map₂_left_unitor {a b} m := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change 𝟙 (𝟙 x) =
        (ρ_ (𝟙 x)).inv ≫ 𝟙 (𝟙 x) ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom
      bicategory
    · change (λ_ m).hom =
        𝟙 (𝟙 a ≫ m) ≫ 𝟙 (𝟙 a) ▷ m ≫ (λ_ m).hom
      simp only [Category.id_comp, id_whiskerRight]
  map₂_right_unitor {a b} m := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change 𝟙 (𝟙 x) =
        (ρ_ (𝟙 x)).inv ≫ 𝟙 x ◁ 𝟙 (𝟙 x) ≫ (ρ_ (𝟙 x)).hom
      bicategory
    · change (ρ_ m).hom =
        𝟙 (m ≫ 𝟙 b) ≫ m ◁ 𝟙 (𝟙 b) ≫ (ρ_ m).hom
      simp only [Category.id_comp, whiskerLeft_id]

/-- The complete original left-object section varies with its given
opposite-axis unit comparisons. -/
def sectRPseudofunctor : B ⥤ᵖ Pseudofunctor C (B × C) where
  obj b := (sectR b C).toPseudofunctor
  map m := sectRStrongTrans m
  map₂ sigma := sectRStrongTransMap sigma
  map₂_id m := sectRStrongTransMap_id m
  map₂_comp sigma tau := sectRStrongTransMap_comp sigma tau
  mapId b := sectRStrongTransId b
  mapComp m n := sectRStrongTransComp m n
  map₂_whisker_left {a b c} m {n p} sigma := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change m ◁ sigma =
        𝟙 (m ≫ n) ≫ m ◁ sigma ≫ 𝟙 (m ≫ p)
      simp only [Category.id_comp, Category.comp_id]
    · change 𝟙 (𝟙 x) =
        (λ_ (𝟙 x)).inv ≫ 𝟙 x ◁ 𝟙 (𝟙 x) ≫ (λ_ (𝟙 x)).hom
      bicategory
  map₂_whisker_right {a b c} {m n} sigma p := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change sigma ▷ p =
        𝟙 (m ≫ p) ≫ sigma ▷ p ≫ 𝟙 (n ≫ p)
      simp only [Category.id_comp, Category.comp_id]
    · change 𝟙 (𝟙 x) =
        (λ_ (𝟙 x)).inv ≫ 𝟙 (𝟙 x) ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom
      bicategory
  map₂_associator m n p := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change (α_ m n p).hom =
        𝟙 ((m ≫ n) ≫ p) ≫ 𝟙 (m ≫ n) ▷ p ≫
          (α_ m n p).hom ≫ m ◁ 𝟙 (n ≫ p) ≫ 𝟙 (m ≫ n ≫ p)
      simp only [Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight]
    · change 𝟙 (𝟙 x) =
        (λ_ (𝟙 x)).inv ≫ (λ_ (𝟙 x)).inv ▷ 𝟙 x ≫
          (α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
          𝟙 x ◁ (λ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).hom
      bicategory
  map₂_left_unitor {a b} m := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change (λ_ m).hom =
        𝟙 (𝟙 a ≫ m) ≫ 𝟙 (𝟙 a) ▷ m ≫ (λ_ m).hom
      simp only [Category.id_comp, id_whiskerRight]
    · change 𝟙 (𝟙 x) =
        (λ_ (𝟙 x)).inv ≫ 𝟙 (𝟙 x) ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom
      bicategory
  map₂_right_unitor {a b} m := by
    apply StrongTrans.homCategory.ext
    intro x
    apply Prod.ext
    · change (ρ_ m).hom =
        𝟙 (m ≫ 𝟙 b) ≫ m ◁ 𝟙 (𝟙 b) ≫ (ρ_ m).hom
      simp only [Category.id_comp, whiskerLeft_id]
    · change 𝟙 (𝟙 x) =
        (λ_ (𝟙 x)).inv ≫ 𝟙 x ◁ 𝟙 (𝟙 x) ≫ (ρ_ (𝟙 x)).hom
      bicategory

/-- The varying right-object section retains the original section pseudofunctor. -/
@[simp] theorem sectLPseudofunctor_obj (c : C) :
    (sectLPseudofunctor B C).obj c = (sectL B c).toPseudofunctor := rfl

/-- A right-object arrow acts by the original complete section transformation. -/
@[simp] theorem sectLPseudofunctor_map {c d : C} (m : c ⟶ d) :
    (sectLPseudofunctor B C).map m = sectLStrongTrans (B := B) m := rfl

/-- A right-object two-cell retains its complete original section modification. -/
@[simp] theorem sectLPseudofunctor_map₂ {c d : C} {m n : c ⟶ d} (sigma : m ⟶ n) :
    (sectLPseudofunctor B C).map₂ sigma = sectLStrongTransMap (B := B) sigma := rfl

/-- The right-object identity comparison is the prescribed whole section Iso. -/
@[simp] theorem sectLPseudofunctor_mapId (c : C) :
    (sectLPseudofunctor B C).mapId c = sectLStrongTransId (B := B) c := rfl

/-- The right-object compositor retains the original whole comparison and both components. -/
@[simp] theorem sectLPseudofunctor_mapComp {c d e : C} (m : c ⟶ d) (n : d ⟶ e) :
    (sectLPseudofunctor B C).mapComp m n = sectLStrongTransComp (B := B) m n := rfl

/-- The varying left-object section retains the original section pseudofunctor. -/
@[simp] theorem sectRPseudofunctor_obj (b : B) :
    (sectRPseudofunctor B C).obj b = (sectR b C).toPseudofunctor := rfl

/-- A left-object arrow acts by the original complete section transformation. -/
@[simp] theorem sectRPseudofunctor_map {b c : B} (m : b ⟶ c) :
    (sectRPseudofunctor B C).map m = sectRStrongTrans (C := C) m := rfl

/-- A left-object two-cell retains its complete original section modification. -/
@[simp] theorem sectRPseudofunctor_map₂ {b c : B} {m n : b ⟶ c} (sigma : m ⟶ n) :
    (sectRPseudofunctor B C).map₂ sigma = sectRStrongTransMap (C := C) sigma := rfl

/-- The left-object identity comparison is the prescribed whole section Iso. -/
@[simp] theorem sectRPseudofunctor_mapId (b : B) :
    (sectRPseudofunctor B C).mapId b = sectRStrongTransId (C := C) b := rfl

/-- The left-object compositor retains the original whole comparison and both components. -/
@[simp] theorem sectRPseudofunctor_mapComp {b c d : B} (m : b ⟶ c) (n : c ⟶ d) :
    (sectRPseudofunctor B C).mapComp m n = sectRStrongTransComp (C := C) m n := rfl

end CategoryTheory.Bicategory.Prod
