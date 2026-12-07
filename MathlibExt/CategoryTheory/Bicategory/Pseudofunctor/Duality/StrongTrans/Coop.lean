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

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Basic

/-!
# The `coop` dual of a strong transformation

`η.coop : G.coop ⟶ F.coop` from `η : F ⟶ G` keeping underlying 1-cells and
reversing 1-cell and 2-cell directions. `Coop` reverses composition of 1-cells
and 2-cells; objects/1-cells/2-cells are defeq original.

Because hom-category composition reverses, `Iso` keeps `hom`/`inv` but swaps
`hom_inv_id`/`inv_hom_id`. `naturality_naturality` symmetric.

## Main definitions
* `coop` — `(F⟶G) → (G.coop⟶F.coop)`, `app a = η.app (Coop.unob a)`
* `coop_id` — preservation of identities (`rfl`)

Composition lemmas deferred to separate module.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

open Pseudofunctor

/-- The `coop` dual of a strong transformation, direction reversed.

`η : F ⟶ G` gives `η.coop : G.coop ⟶ F.coop`.  Components are
`η.app (Coop.unob a)`; the naturality iso keeps the same underlying 2-cell
but lives in `Coop D` whose vertical composition is reversed, so
`hom_inv_id`/`inv_hom_id` are swapped. -/
def coop (η : F ⟶ G) : G.coop ⟶ F.coop where
  app a := η.app (Coop.unob a)
  naturality {_a _b} f :=
    { hom := (η.naturality (Coop.toB f)).hom
      inv := (η.naturality (Coop.toB f)).inv
      hom_inv_id := (η.naturality (Coop.toB f)).inv_hom_id
      inv_hom_id := (η.naturality (Coop.toB f)).hom_inv_id }
  naturality_naturality {_a _b _f _g} θ :=
    (η.naturality_naturality θ).symm
  naturality_id a :=
    naturality_id_coop_lb η (Coop.unob a)
  naturality_comp {_a _b _c} f g :=
    naturality_comp_coop_lb η (Coop.toB g) (Coop.toB f)

/-- `coop` preserves identities, definitionally. -/
theorem coop_id (F : A ⥤ᵖ D) : coop (𝟙 F) = 𝟙 F.coop :=
  rfl

end Pseudofunctor.StrongTrans

end CategoryTheory
