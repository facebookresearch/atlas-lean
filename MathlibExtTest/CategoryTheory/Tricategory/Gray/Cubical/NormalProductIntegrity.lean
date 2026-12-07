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

import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Normality

/-!
# Typed checks of the full normal cubical product

The target and both source axes have independent universe levels. These
checks use the complete constructed pseudofunctor and the original positive
interchanger, including the entire associator equation and cubical unit case.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : Gray.CubicalFunctor (A := A) (B := B) (C := C) obj)

example {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    F.toPseudofunctor.mapComp f g =
      F.toCubicalData.axisMapCompIso f.1 g.1 f.2 g.2 ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
          whiskerLeftIso _ (whiskerRightIso (F.γ f.1 g.2) _) ≪≫
            (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) := rfl

example {p q r s : A × B} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    F.toPseudofunctor.map₂ (α_ f g h).hom =
      (F.toPseudofunctor.mapComp (f ≫ g) h).hom ≫
        (F.toPseudofunctor.mapComp f g).hom ▷ F.toPseudofunctor.map h ≫
          (α_ (F.toPseudofunctor.map f) (F.toPseudofunctor.map g)
            (F.toPseudofunctor.map h)).hom ≫
            F.toPseudofunctor.map f ◁ (F.toPseudofunctor.mapComp g h).inv ≫
              (F.toPseudofunctor.mapComp f (g ≫ h)).inv :=
  F.toPseudofunctor.map₂_associator f g h

example {a a' : A} {b₀ b₁ b₂ : B} (u : b₀ ⟶ b₁)
    (f : a ⟶ a') (v : b₁ ⟶ b₂) :
    let f₀ : (a, b₀) ⟶ (a, b₁) := (𝟙 a, u)
    let g₀ : (a, b₁) ⟶ (a', b₂) := (f, v)
    ∃ H : F.toPseudofunctor.map (f₀ ≫ g₀) =
        F.toPseudofunctor.map f₀ ≫ F.toPseudofunctor.map g₀,
      F.toPseudofunctor.mapComp f₀ g₀ = eqToIso H :=
  F.toCubicalData.productMapComp_fst_identity u f v F.isCubical
