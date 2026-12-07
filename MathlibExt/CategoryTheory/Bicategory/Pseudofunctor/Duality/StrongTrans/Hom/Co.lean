/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Bridges

/-!
# The 2-cell dual on modifications

Constructs `Hom.co` for modifications, the 2-cell dual that reverses direction under `Co`.
Given `Γ : η ⟶ θ` between strong transformations `η θ : F ⟶ G`,
`Hom.co Γ : StrongTrans.co θ ⟶ StrongTrans.co η` reverses the direction
because modifications are 2-cells of the functor bicategory and `Co`
reverses 2-cells.

Components are transported through `Co.unob`, and naturality uses
`Iso.conj_sq` applied to the original modification naturality square.

## Main definitions

* `Pseudofunctor.StrongTrans.Hom.co` – 2-cell dual on modifications, direction reversed.
* `Pseudofunctor.StrongTrans.Hom.co_id` – `co` preserves identities.
* `Pseudofunctor.StrongTrans.Hom.co_comp` – `co` reverses vertical composition.

## Orientation

Modifications reverse under `Co`: a 2-cell `Γ.app a : η.app a ⟶ θ.app a` in `D`
becomes a 2-cell `θ.app a ⟶ η.app a` in `Co D`, so `Hom.co` has type
`(η ⟶ θ) → (co θ ⟶ co η)`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

open scoped Pseudofunctor.StrongTrans

/-- The 2-cell dual of a modification.

`Γ : η ⟶ θ` gives `Hom.co Γ : co θ ⟶ co η`. Direction reverses because `Co`
reverses 2-cells. Components are transported through `Co.unob`, and naturality
uses `Iso.conj_sq` applied to the original naturality square. -/
def Hom.co {η θ : F ⟶ G} (Γ : η ⟶ θ) :
    CategoryTheory.Pseudofunctor.StrongTrans.co θ ⟶
    CategoryTheory.Pseudofunctor.StrongTrans.co η where
  as :=
    { app := fun a => Γ.as.app (Co.unob a)
      naturality := fun {_ _} f =>
        Iso.conj_sq (θ.naturality (Co.toB f)) (η.naturality (Co.toB f)) _ _
          (Γ.as.naturality (Co.toB f)) }

theorem Hom.co_id (η : F ⟶ G) :
    Hom.co (𝟙 η) = 𝟙 (CategoryTheory.Pseudofunctor.StrongTrans.co η) :=
  rfl

theorem Hom.co_comp {η θ ι : F ⟶ G} (Γ : η ⟶ θ) (Δ : θ ⟶ ι) :
    Hom.co (Γ ≫ Δ) = Hom.co Δ ≫ Hom.co Γ :=
  rfl

end Pseudofunctor.StrongTrans

end CategoryTheory
