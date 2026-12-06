/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Actual closed operations on isomorphic Hom objects

The original Hom objects are retained. Their given whole isomorphisms to
internal Hom define evaluation, identity and composition, and the closed
unit and associativity laws prove the corresponding laws on those same
objects. The object, Hom and indexing universes are independent.
-/

noncomputable section
universe u v w
open CategoryTheory Category MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosed.IsoHomOperations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  {I : Type w} (F : I → C) (H : I → I → C)
  (e : ∀ i j, H i j ≅ (ihom (F i)).obj (F j))

/-- Evaluation on the same given Hom object uses its actual whole comparison. -/
def evaluation (i j : I) : F i ⊗ H i j ⟶ F j :=
  F i ◁ (e i j).hom ≫ (ihom.ev (F i)).app (F j)

/-- Identity on the same given Hom object retains the inverse comparison. -/
def identity (i : I) : 𝟙_ C ⟶ H i i :=
  MonoidalClosed.id (F i) ≫ (e i i).inv

/-- Composition on the same given Hom objects retains all three whole comparisons. -/
def composition (i j k : I) : H i j ⊗ H j k ⟶ H i k :=
  ((e i j).hom ⊗ₘ (e j k).hom) ≫ MonoidalClosed.comp (F i) (F j) (F k) ≫ (e i k).inv

/-- Identity is the actual closed identity after the whole Hom comparison. -/
@[reassoc] theorem identity_hom (i : I) :
    identity F H e i ≫ (e i i).hom = MonoidalClosed.id (F i) := by
  simp [identity]

/-- Composition is the actual closed composition after the whole Hom comparison. -/
@[reassoc] theorem composition_hom (i j k : I) :
    composition F H e i j k ≫ (e i k).hom =
      ((e i j).hom ⊗ₘ (e j k).hom) ≫ MonoidalClosed.comp (F i) (F j) (F k) := by
  simp [composition]

/-- Identity evaluates to the actual right unitor on the original object. -/
@[reassoc] theorem identity_evaluation (i : I) :
    F i ◁ identity F H e i ≫ evaluation F H e i i = (ρ_ (F i)).hom := by
  simp only [identity, evaluation, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  exact MonoidalClosed.whiskerLeft_curry_ihom_ev_app (F i) (F i) (ρ_ (F i)).hom

/-- Composition evaluates by the same two original Hom evaluations. -/
@[reassoc] theorem composition_evaluation (i j k : I) :
    F i ◁ composition F H e i j k ≫ evaluation F H e i k =
      (α_ (F i) (H i j) (H j k)).inv ≫ evaluation F H e i j ▷ H j k ≫
        evaluation F H e j k := by
  simp only [composition, evaluation, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc, tensorHom_def, comp_whiskerRight]
  rw [← uncurry_eq, MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc]
  rfl

/-- Left unitality holds on the same given Hom object. -/
@[reassoc] theorem identity_composition (i j : I) :
    (λ_ (H i j)).inv ≫ identity F H e i ▷ H i j ≫ composition F H e i i j = 𝟙 (H i j) := by
  rw [← cancel_mono (e i j).hom]
  simp only [Category.assoc, composition_hom, Category.id_comp, identity,
    comp_whiskerRight, tensorHom_def, inv_hom_whiskerRight_assoc]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, MonoidalClosed.id_comp]
  exact Category.comp_id _

/-- Right unitality holds on the same given Hom object. -/
@[reassoc] theorem composition_identity (i j : I) :
    (ρ_ (H i j)).inv ≫ H i j ◁ identity F H e j ≫ composition F H e i j j = 𝟙 (H i j) := by
  rw [← cancel_mono (e i j).hom]
  simp only [Category.assoc, composition_hom, Category.id_comp, identity,
    whiskerLeft_comp, tensorHom_def', whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [← rightUnitor_inv_naturality_assoc, MonoidalClosed.comp_id]
  exact Category.comp_id _

/-- Associativity holds on all four original objects and the same three Hom carriers. -/
@[reassoc] theorem composition_associativity (i j k l : I) :
    (α_ (H i j) (H j k) (H k l)).inv ≫ composition F H e i j k ▷ H k l ≫
        composition F H e i k l =
      H i j ◁ composition F H e j k l ≫ composition F H e i j l := by
  rw [← cancel_mono (e i l).hom]
  simp only [composition, comp_whiskerRight,
    whiskerLeft_comp, tensorHom_def, whisker_exchange_assoc,
    Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
    ← whisker_exchange_assoc (MonoidalClosed.comp (F i) (F j) (F k)) (e k l).hom,
    ← associator_inv_naturality_right_assoc,
    MonoidalClosed.assoc]

end CategoryTheory.MonoidalClosed.IsoHomOperations
