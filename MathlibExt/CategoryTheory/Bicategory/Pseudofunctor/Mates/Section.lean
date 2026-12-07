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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates

/-!
# Adjunctions mapped through fixed product sections

Fixed product sections preserve the full adjunction data, including the
native identity adjunction's chosen unit and counit.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- A fixed right product section maps an adjunction to the product with
the actual identity adjunction, retaining both chosen caps. -/
theorem mapAdjunction_sectL {a b : A} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) (r : B) :
    (Bicategory.Prod.sectL A r).toPseudofunctor.mapAdjunction adj =
      Bicategory.Adjunction.prodAdj adj (Bicategory.Adjunction.id r) := by
  ext
  · apply Prod.ext
    · change 𝟙 _ ≫ adj.unit ≫ 𝟙 _ = adj.unit
      exact (Category.id_comp _).trans (Category.comp_id _)
    · change 𝟙 _ ≫ 𝟙 _ ≫ (λ_ (𝟙 r)).inv = (ρ_ (𝟙 r)).inv
      simpa only [Category.id_comp] using
        (@Bicategory.unitors_inv_equal B _ r)
  · apply Prod.ext
    · change 𝟙 _ ≫ adj.counit ≫ 𝟙 _ = adj.counit
      exact (Category.id_comp _).trans (Category.comp_id _)
    · change (λ_ (𝟙 r)).hom ≫ 𝟙 _ ≫ 𝟙 _ = (ρ_ (𝟙 r)).hom
      simpa only [Category.comp_id] using
        (@Bicategory.unitors_equal B _ r)

/-- A fixed left product section maps an adjunction to the product with
the actual identity adjunction, retaining both chosen caps. -/
theorem mapAdjunction_sectR {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (l : A) (adj : f ⊣ g) :
    (Bicategory.Prod.sectR l B).toPseudofunctor.mapAdjunction adj =
      Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id l) adj := by
  ext
  · apply Prod.ext
    · change 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (𝟙 l)).inv = (ρ_ (𝟙 l)).inv
      simp only [Category.id_comp]
    · change 𝟙 _ ≫ adj.unit ≫ 𝟙 _ = adj.unit
      exact (Category.id_comp _).trans (Category.comp_id _)
  · apply Prod.ext
    · change (ρ_ (𝟙 l)).hom ≫ 𝟙 _ ≫ 𝟙 _ = (ρ_ (𝟙 l)).hom
      simp only [Category.comp_id]
    · change 𝟙 _ ≫ adj.counit ≫ 𝟙 _ = adj.counit
      exact (Category.id_comp _).trans (Category.comp_id _)

end CategoryTheory.Pseudofunctor
