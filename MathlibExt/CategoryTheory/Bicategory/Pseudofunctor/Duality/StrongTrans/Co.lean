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
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Bridges
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Basic

/-!
# The 2-cell dual on strong transformations

Constructs `η.co : F.co ⟶ G.co` from a strong transformation `η : F ⟶ G`
between pseudofunctors `F G : A ⥤ᵖ D` by reversing 2-cells in the target
bicategory. Components are preserved, naturality isos are inverted, and
coherence uses the left-bracketed `inv` forms from `StrongTrans.Basic`.

## Main definitions

* `Pseudofunctor.StrongTrans.co` – 2-cell dual on strong transformations.
* `Pseudofunctor.StrongTrans.co_id` – `co` preserves identities.
* `Pseudofunctor.StrongTrans.co_comp` – `co` preserves vertical composition.

## Design notes

* `F.co` itself is `Co A ⥤ᵖ Co D` with constraint isos inverted; `η.co`
  preserves the direction of transformations (1-cells of the functor bicategory)
  while reversing their 2-cell data via inversion.
* The laws `co_id` and `co_comp` hold definitionally (`rfl`) because
  `Co` is transparent on objects and 1-cells and `vcomp` / `id` of strong
  transformations are defined componentwise.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G H : A ⥤ᵖ D}

/-- The 2-cell dual of a strong transformation.

`η : F ⟶ G` gives `η.co : F.co ⟶ G.co`. Components are `η.app` transported
through `Co.unob`, and naturality isos are inverted to account for the
reversed 2-cell direction in `Co D`. -/
def co (η : F ⟶ G) : F.co ⟶ G.co where
  app a := η.app (Co.unob a)
  naturality {_ _} f :=
    { hom := (η.naturality (Co.toB f)).inv
      inv := (η.naturality (Co.toB f)).hom
      hom_inv_id := (η.naturality (Co.toB f)).hom_inv_id
      inv_hom_id := (η.naturality (Co.toB f)).inv_hom_id }
  naturality_naturality {_ _} {f g} θ :=
    Iso.conj_sq (η.naturality (Co.toB f)) (η.naturality (Co.toB g)) _ _ (η.naturality_naturality θ)
  naturality_id a := naturality_id_inv_lb η (Co.unob a)
  naturality_comp {_ _ _} f g := naturality_comp_inv_lb η (Co.toB f) (Co.toB g)

theorem co_id (F : A ⥤ᵖ D) : co (𝟙 F) = 𝟙 F.co :=
  rfl

theorem co_comp (η : F ⟶ G) (θ : G ⟶ H) : co (η ≫ θ) = co η ≫ co θ :=
  rfl

end Pseudofunctor.StrongTrans

end CategoryTheory
