/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Pointed.SmashPresentation

open CategoryTheory Limits MonoidalCategory Pointed

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C]

-- The whole pointed descent keeps its original forward map, inverse and both inverse laws.
example {A Z Q T : C} {i : Z ⟶ A} {j : Z ⟶ Q}
    (s : PushoutCocone i j) (hs : IsColimit s)
    (X : Under Q) (l : A ⟶ X.right) (hc : i ≫ l = j ≫ X.hom)
    (g : X ⟶ Under.mk s.inr) (hgLeft : l ≫ g.right = s.inl)
    (k : T ⟶ A) (t : T ⟶ X.right) [Epi t]
    (ht : t ≫ g.right = k ≫ s.inl) (hk : k ≫ l = t) :
    let e := pointedPushoutIsoOfDescentData s hs X l hc g hgLeft k t ht hk
    e.hom.right = PushoutCocone.IsColimit.desc hs l X.hom hc ∧ e.inv = g ∧
      e.hom ≫ e.inv = 𝟙 _ ∧ e.inv ≫ e.hom = 𝟙 _ := by
  let e := pointedPushoutIsoOfDescentData s hs X l hc g hgLeft k t ht hk
  exact ⟨rfl, rfl, e.hom_inv_id, e.inv_hom_id⟩

variable [CartesianMonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C] [HasFiniteColimits C] (P : C) (hP : IsTerminal P)

-- The actual forward associator retains the complete two-stage quotient equation.
example (X Y Z : Under P) :
    let q (A B : Under P) :
        A.right ⊗ B.right ⟶ (((smash P hP).obj A).obj B).right :=
      (smashPresentation P hP A B).2.1.inl
    ((q X Y ▷ Z.right) ≫ q (((smash P hP).obj X).obj Y) Z) ≫
        (smashAssociator P hP X Y Z).hom.right =
      (α_ X.right Y.right Z.right).hom ≫
        (X.right ◁ q Y Z) ≫ q X (((smash P hP).obj Y).obj Z) :=
  smashAssociator_hom_quotient P hP X Y Z

-- The same original associator inverse has its full opposite quotient equation.
example (X Y Z : Under P) :
    let q (A B : Under P) :
        A.right ⊗ B.right ⟶ (((smash P hP).obj A).obj B).right :=
      (smashPresentation P hP A B).2.1.inl
    ((X.right ◁ q Y Z) ≫ q X (((smash P hP).obj Y).obj Z)) ≫
        (smashAssociator P hP X Y Z).inv.right =
      (α_ X.right Y.right Z.right).inv ≫
        (q X Y ▷ Z.right) ≫ q (((smash P hP).obj X).obj Y) Z :=
  smashAssociator_inv_quotient P hP X Y Z
