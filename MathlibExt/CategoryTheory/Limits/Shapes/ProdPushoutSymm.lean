/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace CategoryTheory.Limits

/-!
# Fixed-right product-pushout symmetry adapter

For a fixed object `Z`, a pushout square obtained by taking products `Z × X`
at all four corners gives the corresponding pushout square with products
`X × Z`, through the four product symmetry isomorphisms. The assertion
starts with the given fixed-left product pushout square.
-/

/-- Let `Z`, `X`, `Y`, `X′`, `Y′` be objects in a category with binary products, with maps
forming a square. If their products with `Z` on the left form a pushout
square, the corresponding products with `Z` on the right also form a
pushout square, using the product symmetries at the four corners. -/
theorem isPushout_prod_map_fixedRight_of_fixedLeft
    {C : Type uC} [Category.{vC} C] [HasBinaryProducts C]
    {Z X Y X' Y' : C}
    {f : X ⟶ Y} {g : X ⟶ X'} {inl : Y ⟶ Y'} {inr : X' ⟶ Y'}
    (hL : IsPushout
      (prod.map (𝟙 Z) f) (prod.map (𝟙 Z) g)
      (prod.map (𝟙 Z) inl) (prod.map (𝟙 Z) inr)) :
    IsPushout
      (prod.map f (𝟙 Z)) (prod.map g (𝟙 Z))
      (prod.map inl (𝟙 Z)) (prod.map inr (𝟙 Z)) :=
  hL.of_iso
    (prod.braiding Z X) (prod.braiding Z Y)
    (prod.braiding Z X') (prod.braiding Z Y')
    (braid_natural (𝟙 Z) f) (braid_natural (𝟙 Z) g)
    (braid_natural (𝟙 Z) inl) (braid_natural (𝟙 Z) inr)

end CategoryTheory.Limits
