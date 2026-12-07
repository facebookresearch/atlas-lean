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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.AdjunctionReflection
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Specified adjunction reflection regression

The general client retains six independent bicategory universes and only the
four required local hypotheses. A concrete category example reflects the
bottom-point/terminal adjunction and rejects invertibility of its counit and
the opposite adjoint direction.
-/

namespace CategoryTheory.Pseudofunctor.AdjunctionReflectionTest

open CategoryTheory Category Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

section IndependentUniverses

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  [(F.toPrelaxFunctor.mapFunctor a a).Full]
  [(F.toPrelaxFunctor.mapFunctor b b).Full]
  [(F.toPrelaxFunctor.mapFunctor a b).Faithful]
  [(F.toPrelaxFunctor.mapFunctor b a).Faithful]

example (adj : F.map f ⊣ F.map g) :
    (F.mapAdjunction (F.reflectAdjunction adj)).unit = adj.unit := by
  rw [F.mapAdjunction_reflectAdjunction]

example (adj : F.map f ⊣ F.map g) :
    (F.mapAdjunction (F.reflectAdjunction adj)).counit = adj.counit := by
  rw [F.mapAdjunction_reflectAdjunction]

example (adj : F.map f ⊣ F.map g) :
    leftZigzag (F.reflectAdjunction adj).unit (F.reflectAdjunction adj).counit =
      (λ_ f).hom ≫ (ρ_ f).inv :=
  (F.reflectAdjunction adj).left_triangle

example (adj : F.map f ⊣ F.map g) :
    rightZigzag (F.reflectAdjunction adj).unit (F.reflectAdjunction adj).counit =
      (ρ_ g).hom ≫ (λ_ g).inv :=
  (F.reflectAdjunction adj).right_triangle

end IndependentUniverses

private def chooseBottom : PUnit ⥤ Fin 2 := (Functor.const PUnit).obj (0 : Fin 2)

private def collapse : Fin 2 ⥤ PUnit := (Functor.const (Fin 2)).obj PUnit.unit

private def bottomAdjunction : CategoryTheory.Adjunction chooseBottom collapse where
  unit := { app := fun X => homOfLE (le_of_eq (Subsingleton.elim X PUnit.unit)) }
  counit := { app := fun X => homOfLE (show (0 : Fin 2) ≤ X from Nat.zero_le X.val) }

private noncomputable def reflectedBottomAdjunction :
    Bicategory.Adjunction chooseBottom.toCatHom collapse.toCatHom := by
  let F := Pseudofunctor.id Cat.{0, 0}
  letI : (F.toPrelaxFunctor.mapFunctor (Cat.of PUnit) (Cat.of PUnit)).Full := by
    change (𝟭 (Cat.of PUnit ⟶ Cat.of PUnit)).Full
    infer_instance
  letI : (F.toPrelaxFunctor.mapFunctor (Cat.of (Fin 2)) (Cat.of (Fin 2))).Full := by
    change (𝟭 (Cat.of (Fin 2) ⟶ Cat.of (Fin 2))).Full
    infer_instance
  letI : (F.toPrelaxFunctor.mapFunctor (Cat.of PUnit) (Cat.of (Fin 2))).Faithful := by
    change (𝟭 (Cat.of PUnit ⟶ Cat.of (Fin 2))).Faithful
    infer_instance
  letI : (F.toPrelaxFunctor.mapFunctor (Cat.of (Fin 2)) (Cat.of PUnit)).Faithful := by
    change (𝟭 (Cat.of (Fin 2) ⟶ Cat.of PUnit)).Faithful
    infer_instance
  exact F.reflectAdjunction (F.mapAdjunction bottomAdjunction.toCat)

example : Bicategory.IsLeftAdjoint chooseBottom.toCatHom :=
  Bicategory.IsLeftAdjoint.mk reflectedBottomAdjunction

example : ¬ IsIso reflectedBottomAdjunction.counit := by
  intro h
  let _ := h
  have hbad : (1 : Fin 2) ≤ 0 :=
    leOfHom ((inv reflectedBottomAdjunction.counit).toNatTrans.app (1 : Fin 2))
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hbad

example : ¬ Bicategory.IsRightAdjoint chooseBottom.toCatHom := by
  intro h
  let _ := h
  have hbad : (1 : Fin 2) ≤ 0 :=
    leOfHom ((CategoryTheory.Adjunction.ofCat
      (Bicategory.Adjunction.ofIsRightAdjoint chooseBottom.toCatHom)).unit.app (1 : Fin 2))
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hbad

end CategoryTheory.Pseudofunctor.AdjunctionReflectionTest
