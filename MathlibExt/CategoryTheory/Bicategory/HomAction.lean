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

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Canonical hom actions of endomorphism monoidal categories

Let `B` be a bicategory. For `x y a : B`, `CategoryTheory.EndMonoidal x`
acts on hom-categories by whiskering: on the left on `(x ⟶ y)` by
precomposition (`e ≫ f`, associator `α_`, unitor `λ_`), and on the right on
`(a ⟶ x)` by postcomposition (`d ≫ e`, associator `(α_).symm`, unitor `ρ_`).

These are named definitions, never global or scoped instances, so consumers
install them locally. No `MonoidalCategory.Module` objects are defined here.
-/

@[expose] public section

namespace CategoryTheory
namespace Bicategory
namespace HomAction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Canonical left action of `EndMonoidal x` on `(x ⟶ y)` by precomposition. -/
@[instance_reducible]
def leftAction (x y : B) :
    MonoidalCategory.MonoidalLeftAction (EndMonoidal x) (x ⟶ y) where
  actionObj t r := t ≫ r
  actionHomLeft := fun {t t'} f r =>
    CategoryTheory.Bicategory.whiskerRight f r
  actionHomRight := fun t {r s} g =>
    CategoryTheory.Bicategory.whiskerLeft t g
  actionAssocIso t t' r := CategoryTheory.Bicategory.associator t t' r
  actionUnitIso r := CategoryTheory.Bicategory.leftUnitor r
  actionHom_comp := by
    intro t₁ t₂ t₃ r₁ r₂ r₃ f₁ f₂ g₁ g₂
    simp only [CategoryTheory.Bicategory.comp_whiskerRight,
      CategoryTheory.Bicategory.whiskerLeft_comp, Category.assoc,
      CategoryTheory.Bicategory.whisker_exchange_assoc]

/-- Canonical right action of `EndMonoidal x` on `(a ⟶ x)` by postcomposition. -/
@[instance_reducible]
def rightAction (a x : B) :
    MonoidalCategory.MonoidalRightAction (EndMonoidal x) (a ⟶ x) where
  actionObj l t := l ≫ t
  actionHomRight := fun l {t t'} g =>
    CategoryTheory.Bicategory.whiskerLeft l g
  actionHomLeft := fun {l m} f t =>
    CategoryTheory.Bicategory.whiskerRight f t
  actionAssocIso l t t' :=
    (CategoryTheory.Bicategory.associator l t t').symm
  actionUnitIso l := CategoryTheory.Bicategory.rightUnitor l
  actionHom_comp := by
    intro l₁ l₂ l₃ t₁ t₂ t₃ f₁ f₂ g₁ g₂
    simp only [CategoryTheory.Bicategory.comp_whiskerRight,
      CategoryTheory.Bicategory.whiskerLeft_comp, Category.assoc,
      CategoryTheory.Bicategory.whisker_exchange_assoc]

/-- Left action object is precomposition. -/
@[simp]
theorem leftAction_actionObj (x y : B) (t : EndMonoidal x) (r : x ⟶ y) :
    (leftAction x y).actionObj t r = t ≫ r :=
  rfl

/-- Left action of an acting 2-cell is right whiskering. -/
@[simp]
theorem leftAction_actionHomLeft (x y : B) {t t' : EndMonoidal x}
    (f : t ⟶ t') (r : x ⟶ y) :
    (leftAction x y).actionHomLeft f r =
      CategoryTheory.Bicategory.whiskerRight f r :=
  rfl

/-- Left action of an acted 2-cell is left whiskering. -/
@[simp]
theorem leftAction_actionHomRight (x y : B) (t : EndMonoidal x)
    {r s : x ⟶ y} (g : r ⟶ s) :
    (leftAction x y).actionHomRight t g =
      CategoryTheory.Bicategory.whiskerLeft t g :=
  rfl

/-- Left associator is the bicategorical associator. -/
@[simp]
theorem leftAction_actionAssocIso (x y : B) (t t' : EndMonoidal x)
    (r : x ⟶ y) :
    (leftAction x y).actionAssocIso t t' r =
      CategoryTheory.Bicategory.associator t t' r :=
  rfl

/-- Left unitor is the bicategorical left unitor. -/
@[simp]
theorem leftAction_actionUnitIso (x y : B) (r : x ⟶ y) :
    (leftAction x y).actionUnitIso r =
      CategoryTheory.Bicategory.leftUnitor r :=
  rfl

/-- Right action object is postcomposition. -/
@[simp]
theorem rightAction_actionObj (a x : B) (l : a ⟶ x) (t : EndMonoidal x) :
    (rightAction a x).actionObj l t = l ≫ t :=
  rfl

/-- Right action of an acting 2-cell is left whiskering. -/
@[simp]
theorem rightAction_actionHomRight (a x : B) (l : a ⟶ x)
    {t t' : EndMonoidal x} (g : t ⟶ t') :
    (rightAction a x).actionHomRight l g =
      CategoryTheory.Bicategory.whiskerLeft l g :=
  rfl

/-- Right action of an acted 2-cell is right whiskering. -/
@[simp]
theorem rightAction_actionHomLeft (a x : B) {l m : a ⟶ x}
    (f : l ⟶ m) (t : EndMonoidal x) :
    (rightAction a x).actionHomLeft f t =
      CategoryTheory.Bicategory.whiskerRight f t :=
  rfl

/-- Right associator is the inverse bicategorical associator. -/
@[simp]
theorem rightAction_actionAssocIso (a x : B) (l : a ⟶ x)
    (t t' : EndMonoidal x) :
    (rightAction a x).actionAssocIso l t t' =
      (CategoryTheory.Bicategory.associator l t t').symm :=
  rfl

/-- Right unitor is the bicategorical right unitor. -/
@[simp]
theorem rightAction_actionUnitIso (a x : B) (l : a ⟶ x) :
    (rightAction a x).actionUnitIso l =
      CategoryTheory.Bicategory.rightUnitor l :=
  rfl

end HomAction
end Bicategory
end CategoryTheory
