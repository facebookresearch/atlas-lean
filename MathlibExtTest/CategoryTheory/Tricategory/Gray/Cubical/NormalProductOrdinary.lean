/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.NormalPseudofunctor

/-!
# Ordinary imports of the normal cubical product

The original complete unit Iso and second mixed identity comparison are checked.
The normal presentation retains the full pseudofunctor and exposes the second law.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : Gray.CubicalFunctor (A := A) (B := B) (C := C) obj)

example : Gray.NormalCubicalPseudofunctor A B C := F.toNormalPseudofunctor

example : F.toNormalPseudofunctor.toStrictlyUnitaryPseudofunctor.toPseudofunctor =
    F.toPseudofunctor :=
  F.toNormalPseudofunctor_toPseudofunctor

example (p : A × B) : F.toPseudofunctor.mapId p =
    eqToIso (F.toCubicalData.productPseudofunctor_map_id F.isCubical p) :=
  F.toCubicalData.productPseudofunctor_normal_unit F.isCubical p

example {a₀ a₁ a₂ : A} {b b' : B} (f : a₀ ⟶ a₁) (u : b ⟶ b') (g : a₁ ⟶ a₂) :
    let e : (a₀, b) ⟶ (a₁, b') := (f, u)
    let e' : (a₁, b') ⟶ (a₂, b') := (g, 𝟙 b')
    ∃ H : F.toPseudofunctor.map (e ≫ e') =
        F.toPseudofunctor.map e ≫ F.toPseudofunctor.map e',
      F.toPseudofunctor.mapComp e e' = eqToIso H :=
  F.toCubicalData.productMapComp_snd_identity f u g F.isCubical

example {a₀ a₁ a₂ : A} {b b' : B} (f : a₀ ⟶ a₁) (u : b ⟶ b') (g : a₁ ⟶ a₂) :
    let e : (a₀, b) ⟶ (a₁, b') := (f, u)
    let e' : (a₁, b') ⟶ (a₂, b') := (g, 𝟙 b')
    ∃ H : F.toNormalPseudofunctor.toStrictlyUnitaryPseudofunctor.toPseudofunctor.map
          (e ≫ e') =
        F.toNormalPseudofunctor.toStrictlyUnitaryPseudofunctor.toPseudofunctor.map e ≫
          F.toNormalPseudofunctor.toStrictlyUnitaryPseudofunctor.toPseudofunctor.map e',
      F.toNormalPseudofunctor.toStrictlyUnitaryPseudofunctor.toPseudofunctor.mapComp
        e e' = eqToIso H :=
  F.toNormalPseudofunctor.mapComp_snd_identity f u g
