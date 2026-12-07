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
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop

/-!
# The `coop` dual of a modification (2-cell reversal)

Constructs `Hom.coop Γ : StrongTrans.coop θ ⟶ StrongTrans.coop η` from
`Γ : η ⟶ θ` by keeping the underlying 2-cell components and reversing both
1-cell and 2-cell directions in the target bicategory.

Because `Coop` reverses 1-cells and 2-cells, the modification direction is
reversed:

* `Γ : η ⟶ θ` maps to `Hom.coop Γ : StrongTrans.coop θ ⟶ StrongTrans.coop η`;
* components are `Γ.app (Coop.unob a)`;
* naturality uses `.symm` because vertical composition in `Coop` is reversed.

## Main definitions

* `Pseudofunctor.StrongTrans.Hom.coop` – `coop` dual of a modification,
  direction reversed.
* `Pseudofunctor.StrongTrans.Hom.coop_id` – preservation of identities, `rfl`.
* `Pseudofunctor.StrongTrans.Hom.coop_comp` – reversal of vertical composition,
  `rfl`.

## Implementation notes

* `coop_id` and `coop_comp` are `rfl` because `Coop` is transparent on
  objects and `homCategory` composition is reversed definitionally.
* Uses integrated `StrongTrans.coop` core from `StrongTrans.Coop`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

/-- The `coop` dual of a modification, direction reversed.

`Γ : η ⟶ θ` gives `Hom.coop Γ : StrongTrans.coop θ ⟶ StrongTrans.coop η`.
Components are `Γ.as.app (Coop.unob a)`; naturality is the symmetric form of
`Γ.as.naturality`. -/
def Hom.coop {η θ : F ⟶ G} (Γ : η ⟶ θ) : StrongTrans.coop θ ⟶ StrongTrans.coop η where
  as :=
    { app a := Γ.as.app (Coop.unob a)
      naturality {_a _b} f := (Γ.as.naturality (Coop.toB f)).symm }

/-- `coop` preserves identities on modifications, definitionally. -/
theorem Hom.coop_id (η : F ⟶ G) : Hom.coop (𝟙 η) = 𝟙 (StrongTrans.coop η) :=
  rfl

/-- `coop` reverses vertical composition of modifications, definitionally. -/
theorem Hom.coop_comp {η θ ι : F ⟶ G} (Γ : η ⟶ θ) (Δ : θ ⟶ ι) :
    Hom.coop (Γ ≫ Δ) = Hom.coop Δ ≫ Hom.coop Γ :=
  rfl

end Pseudofunctor.StrongTrans

end CategoryTheory
