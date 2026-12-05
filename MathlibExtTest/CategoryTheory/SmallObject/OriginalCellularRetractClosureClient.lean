/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.SmallObject.CellularRetractsClosure

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.SmallObject.CellularNormalization
open CategoryTheory.SmallObject.CellularRetractsClosure

universe u v w ν

variable {C : Type u} [Category.{v} C]
  {P : MorphismProperty C} {J : Type w}
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {A B X Z : C} {f : A ⟶ B} (a : A ⟶ X)

example [HasPushoutsAlong a] {q : X ⟶ Z} {b : B ⟶ Z} (sq : IsPushout a f q b)
    (c : (P.coproducts.{ν}).pushouts.TransfiniteCompositionOfShape J f) (j : J) :
    (cobaseChangePresentation P c a sq).F.obj j =
      pushout (c.isoBot.inv ≫ c.F.map (homOfLE (bot_le : (⊥ : J) ≤ j))) a :=
  cobaseChangePresentation_stage P c a sq j

example {U V : C} {g : U ⟶ V} (R : RetractArrow f g)
    [HasPushout f a] [HasPushout g (R.r.left ≫ a)] :
    (pushout.inl f a ≫ (pushoutRetract R a).i.right =
      R.i.right ≫ pushout.inl g (R.r.left ≫ a)) ∧
    (pushout.inr g (R.r.left ≫ a) ≫ (pushoutRetract R a).r.right = pushout.inr f a) :=
  ⟨(pushoutRetract_coprojections R a).1, (pushoutRetract_coprojections R a).2.2.2⟩

example [HasPushouts C] [HasColimitsOfSize.{w, w} C]
    (c : (cellularClosure.{w, ν} P).retracts.TransfiniteCompositionOfShape J f) :
    (cellularClosure.{w, ν} P).retracts f :=
  cellularRetracts_mem_of_presentation P c
