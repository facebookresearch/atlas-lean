/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconAdjunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ v₁ v₂ w₁ w₂
open CategoryTheory CategoryTheory.Bicategory
example {B : Type u₁} [Bicategory.{w₁,v₁} B] {C : Type u₂} [Bicategory.{w₂,v₂} C]
    {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G)
    {a b : B} (f : a ⟶ b) (g : b ⟶ a) (η : 𝟙 a ⟶ f ≫ g) :
    F.mapUnit f g η ≫ (α.homIso a b).hom.app f ▷ (F.homFunctor b a).obj g ≫
      (G.homFunctor a b).obj f ◁ (α.homIso b a).hom.app g = G.mapUnit f g η :=
  α.mapUnit_naturality f g η
example {B : Type u₁} [Bicategory.{w₁,v₁} B] {C : Type u₂} [Bicategory.{w₂,v₂} C]
    {o : B → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    ((F.mapAdjunction adj).ofIsoLeft ((α.homIso a b).app f)).ofIsoRight
      ((α.homIso b a).app g).symm = G.mapAdjunction adj := α.mapAdjunction_naturality adj
