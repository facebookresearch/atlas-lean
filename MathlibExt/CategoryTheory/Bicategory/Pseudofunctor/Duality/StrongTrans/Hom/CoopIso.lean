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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Coop

/-!
# Isomorphism transport under `coop` for strong transformations

Given an isomorphism `Y : η ≅ θ` between strong transformations, this module
produces an isomorphism between their `coop` duals. Because `Coop` reverses
both 1-cells and 2-cells, a modification `η ⟶ θ` becomes
`StrongTrans.coop θ ⟶ StrongTrans.coop η`, so the induced isomorphism has type
`coop θ ≅ coop η`.

The construction applies `Hom.coop` to the underlying modifications `Y.hom`
and `Y.inv`, with the unit laws discharged by `Hom.coop_comp` and
`Hom.coop_id`.

## Main definitions

* `Pseudofunctor.StrongTrans.coopIso` – isomorphism `coop θ ≅ coop η` obtained
  from `Y : η ≅ θ`, direction reversed.

## Orientation

`Y : η ≅ θ` yields `coopIso Y : coop θ ≅ coop η`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D} {η θ : F ⟶ G}

/-- An isomorphism of strong transformations induces an isomorphism of their
`coop` duals, with direction reversed.

`Y : η ≅ θ` gives `coopIso Y : coop θ ≅ coop η`. -/
def coopIso (Y : η ≅ θ) : coop θ ≅ coop η where
  hom := Hom.coop Y.hom
  inv := Hom.coop Y.inv
  hom_inv_id := (Hom.coop_comp Y.inv Y.hom).symm.trans
    ((congrArg Hom.coop Y.inv_hom_id).trans (Hom.coop_id _))
  inv_hom_id := (Hom.coop_comp Y.hom Y.inv).symm.trans
    ((congrArg Hom.coop Y.hom_inv_id).trans (Hom.coop_id _))

end Pseudofunctor.StrongTrans

end CategoryTheory
