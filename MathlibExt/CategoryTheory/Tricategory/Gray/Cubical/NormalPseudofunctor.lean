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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Normality

/-!
# Normal pseudofunctors with the prescribed mixed identity comparisons

The ordinary normal pseudofunctor is Mathlib's strictly unitary
pseudofunctor. The two mixed comparison conditions are recorded on its
complete original constraint Isos.
-/

@[expose] public section

namespace CategoryTheory.Gray

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable (A : Type u₁) [Bicategory.{w₁, v₁} A]
  (B : Type u₂) [Bicategory.{w₂, v₂} B]
  (C : Type u₃) [Bicategory.{w₃, v₃} C]

/-- A normal cartesian pseudofunctor with both prescribed mixed identity conditions. -/
structure NormalCubicalPseudofunctor extends StrictlyUnitaryPseudofunctor (A × B) C where
  /-- The comparison is equality transport when the first first-variable arrow is identity. -/
  mapComp_fst_identity {a a' : A} {b₀ b₁ b₂ : B}
      (u : b₀ ⟶ b₁) (f : a ⟶ a') (v : b₁ ⟶ b₂) :
      let e : (a, b₀) ⟶ (a, b₁) := (𝟙 a, u)
      let e' : (a, b₁) ⟶ (a', b₂) := (f, v)
      ∃ H : map (e ≫ e') = map e ≫ map e', mapComp e e' = eqToIso H
  /-- The comparison is equality transport when the second second-variable arrow is identity. -/
  mapComp_snd_identity {a₀ a₁ a₂ : A} {b b' : B}
      (f : a₀ ⟶ a₁) (u : b ⟶ b') (g : a₁ ⟶ a₂) :
      let e : (a₀, b) ⟶ (a₁, b') := (f, u)
      let e' : (a₁, b') ⟶ (a₂, b') := (g, 𝟙 b')
      ∃ H : map (e ≫ e') = map e ≫ map e', mapComp e e' = eqToIso H

namespace CubicalFunctor

variable {A B C} [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C]
  {obj : A → B → C}

/-- The full product construction satisfies normality and both mixed identity conditions. -/
def toNormalPseudofunctor (F : CubicalFunctor (A := A) (B := B) (C := C) obj) :
    NormalCubicalPseudofunctor A B C where
  toStrictlyUnitaryPseudofunctor :=
    { toPseudofunctor := F.toPseudofunctor
      map_id := F.toCubicalData.productPseudofunctor_map_id F.isCubical
      mapId_eq_eqToIso := F.toCubicalData.productPseudofunctor_normal_unit F.isCubical }
  mapComp_fst_identity := fun {_ _} {_ _ _} u f v =>
    F.toCubicalData.productMapComp_fst_identity u f v F.isCubical
  mapComp_snd_identity := fun {_ _ _} {_ _} f u g =>
    F.toCubicalData.productMapComp_snd_identity f u g F.isCubical

/-- The normal presentation retains the entire constructed pseudofunctor. -/
theorem toNormalPseudofunctor_toPseudofunctor
    (F : CubicalFunctor (A := A) (B := B) (C := C) obj) :
    F.toNormalPseudofunctor.toStrictlyUnitaryPseudofunctor.toPseudofunctor =
      F.toPseudofunctor := rfl

end CubicalFunctor

end CategoryTheory.Gray
