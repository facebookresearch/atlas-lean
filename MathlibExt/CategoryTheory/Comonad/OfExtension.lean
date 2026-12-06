/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Comonads from coextension operators

Let `S : C ⥤ C` be an endofunctor with a natural transformation `ε : S ⟶ 𝟭 C` and a coextension
operator `L : (S X ⟶ Y) → (S X ⟶ S Y)` satisfying `L b ≫ ε = b`, `L (ε ≫ f) = S.map f` and
`L (L b ≫ b') = L b ≫ L b'`. Then there is a unique comultiplication `δ : S ⟶ S ⋙ S` making
`(S, ε, δ)` satisfy the comonad laws with `L b = δ ≫ S.map b`, namely `δ X = L (𝟙 (S X))`. This is
the dual of the Kleisli-triple presentation of monads.

## Main results

* `CategoryTheory.exists_unique_comul_of_coextension`
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory

/-- A coextension operator `L` compatible with `ε` determines a unique `δ : S ⟶ S ⋙ S` satisfying
the counit and coassociativity laws, with `L b = δ.app X ≫ S.map b`. -/
theorem exists_unique_comul_of_coextension
    {C : Type u} [Category.{v} C]
    (S : C ⥤ C) (ε : S ⟶ 𝟭 C)
    (L : ∀ {X Y : C}, (S.obj X ⟶ Y) → (S.obj X ⟶ S.obj Y))
    (lift_counit : ∀ {X Y : C} (b : S.obj X ⟶ Y), L b ≫ ε.app Y = b)
    (lift_map : ∀ {X Y : C} (f : X ⟶ Y), L (ε.app X ≫ f) = S.map f)
    (lift_assoc : ∀ {X Y Z : C} (b : S.obj X ⟶ Y) (b' : S.obj Y ⟶ Z),
      L (L b ≫ b') = L b ≫ L b') :
    ∃! δ : S ⟶ S ⋙ S,
      (∀ X : C, δ.app X ≫ ε.app (S.obj X) = 𝟙 (S.obj X)) ∧
      (∀ X : C, δ.app X ≫ S.map (ε.app X) = 𝟙 (S.obj X)) ∧
      (∀ X : C, δ.app X ≫ S.map (δ.app X) = δ.app X ≫ δ.app (S.obj X)) ∧
      (∀ (X Y : C) (b : S.obj X ⟶ Y), L b = δ.app X ≫ S.map b) := by
  let δ : S ⟶ S ⋙ S :=
    { app := fun X => L (𝟙 (S.obj X))
      naturality := by
        intro X Y f
        calc
          S.map f ≫ L (𝟙 (S.obj Y)) =
              L (ε.app X ≫ f) ≫ L (𝟙 (S.obj Y)) := by rw [lift_map]
          _ = L (L (ε.app X ≫ f) ≫ 𝟙 (S.obj Y)) :=
            (lift_assoc (ε.app X ≫ f) (𝟙 (S.obj Y))).symm
          _ = L (S.map f) := by rw [Category.comp_id, lift_map]
          _ = L (L (𝟙 (S.obj X)) ≫ (ε.app (S.obj X) ≫ S.map f)) := by
            congr 1
            rw [← Category.assoc, lift_counit]
            exact (Category.id_comp _).symm
          _ = L (𝟙 (S.obj X)) ≫ L (ε.app (S.obj X) ≫ S.map f) :=
            lift_assoc (𝟙 (S.obj X)) (ε.app (S.obj X) ≫ S.map f)
          _ = L (𝟙 (S.obj X)) ≫ S.map (S.map f) := by rw [lift_map] }
  have hrec : ∀ (X Y : C) (b : S.obj X ⟶ Y),
      L b = δ.app X ≫ S.map b := by
    intro X Y b
    change L b = L (𝟙 (S.obj X)) ≫ S.map b
    calc
      L b = L (L (𝟙 (S.obj X)) ≫ (ε.app (S.obj X) ≫ b)) := by
        congr 1
        rw [← Category.assoc, lift_counit]
        exact (Category.id_comp _).symm
      _ = L (𝟙 (S.obj X)) ≫ L (ε.app (S.obj X) ≫ b) :=
        lift_assoc (𝟙 (S.obj X)) (ε.app (S.obj X) ≫ b)
      _ = L (𝟙 (S.obj X)) ≫ S.map b := by rw [lift_map]
  have hleft : ∀ X : C, δ.app X ≫ ε.app (S.obj X) = 𝟙 (S.obj X) := by
    intro X
    exact lift_counit (𝟙 (S.obj X))
  have hright : ∀ X : C, δ.app X ≫ S.map (ε.app X) = 𝟙 (S.obj X) := by
    intro X
    calc
      δ.app X ≫ S.map (ε.app X) = L (ε.app X) :=
        (hrec X X (ε.app X)).symm
      _ = S.map (𝟙 X) := by simpa using (lift_map (𝟙 X))
      _ = 𝟙 (S.obj X) := S.map_id X
  have hcoassoc : ∀ X : C,
      δ.app X ≫ S.map (δ.app X) = δ.app X ≫ δ.app (S.obj X) := by
    intro X
    change L (𝟙 (S.obj X)) ≫ S.map (L (𝟙 (S.obj X))) =
      L (𝟙 (S.obj X)) ≫ L (𝟙 (S.obj (S.obj X)))
    calc
      L (𝟙 (S.obj X)) ≫ S.map (L (𝟙 (S.obj X))) =
          L (𝟙 (S.obj X)) ≫
            L (ε.app (S.obj X) ≫ L (𝟙 (S.obj X))) := by rw [lift_map]
      _ = L (L (𝟙 (S.obj X)) ≫
            (ε.app (S.obj X) ≫ L (𝟙 (S.obj X)))) :=
        (lift_assoc (𝟙 (S.obj X))
          (ε.app (S.obj X) ≫ L (𝟙 (S.obj X)))).symm
      _ = L (L (𝟙 (S.obj X))) := by
        congr 1
        rw [← Category.assoc, lift_counit]
        exact Category.id_comp _
      _ = L (L (𝟙 (S.obj X)) ≫ 𝟙 (S.obj (S.obj X))) := by
        rw [Category.comp_id]
      _ = L (𝟙 (S.obj X)) ≫ L (𝟙 (S.obj (S.obj X))) :=
        lift_assoc (𝟙 (S.obj X)) (𝟙 (S.obj (S.obj X)))
  refine ⟨δ, ⟨hleft, hright, hcoassoc, hrec⟩, ?_⟩
  intro δ' hδ'
  ext X
  change δ'.app X = L (𝟙 (S.obj X))
  simpa using (hδ'.2.2.2 X (S.obj X) (𝟙 (S.obj X))).symm

end CategoryTheory
