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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Strong transformations between product sections

Varying the fixed object of either product-section pseudofunctor gives a
strong transformation. The components and unit constraints are those of
the original bicategory product.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Bicategory.Prod

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Vary the fixed right-hand object in `sectL`. -/
def sectLStrongTrans {c d : C} (m : c ⟶ d) :
    (sectL B c).toPseudofunctor ⟶ (sectL B d).toPseudofunctor where
  app X := (𝟙 X, m)
  naturality f := Iso.prod ((ρ_ f) ≪≫ (λ_ f).symm) ((λ_ m) ≪≫ (ρ_ m).symm)
  naturality_naturality η := by
    apply Prod.ext
    · exact (StrongTrans.id (Pseudofunctor.id B)).naturality_naturality η
    · change (𝟙 (𝟙 c) ▷ m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) = ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ 𝟙 (𝟙 d))
      bicategory
  naturality_id X := by
    apply Prod.ext
    · exact (StrongTrans.id (Pseudofunctor.id B)).naturality_id X
    · change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ 𝟙 (𝟙 d)) = (𝟙 (𝟙 c) ▷ m) ≫ (λ_ m).hom ≫ (ρ_ m).inv
      bicategory
  naturality_comp f g := by
    apply Prod.ext
    · exact (StrongTrans.id (Pseudofunctor.id B)).naturality_comp f g
    · change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ (λ_ (𝟙 d)).inv) =
          ((λ_ (𝟙 c)).inv ▷ m) ≫ (α_ (𝟙 c) (𝟙 c) m).hom ≫
          (𝟙 c ◁ ((λ_ m).hom ≫ (ρ_ m).inv)) ≫ (α_ (𝟙 c) m (𝟙 d)).inv ≫
          (((λ_ m).hom ≫ (ρ_ m).inv) ▷ 𝟙 d) ≫ (α_ m (𝟙 d) (𝟙 d)).hom
      bicategory

/-- Vary the fixed left-hand object in `sectR`. -/
def sectRStrongTrans {b c : B} (m : b ⟶ c) :
    (sectR b C).toPseudofunctor ⟶ (sectR c C).toPseudofunctor where
  app Y := (m, 𝟙 Y)
  naturality f := Iso.prod ((λ_ m) ≪≫ (ρ_ m).symm) ((ρ_ f) ≪≫ (λ_ f).symm)
  naturality_naturality η := by
    apply Prod.ext
    · change (𝟙 (𝟙 b) ▷ m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) = ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ 𝟙 (𝟙 c))
      bicategory
    · exact (StrongTrans.id (Pseudofunctor.id C)).naturality_naturality η
  naturality_id X := by
    apply Prod.ext
    · change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ 𝟙 (𝟙 c)) = (𝟙 (𝟙 b) ▷ m) ≫ (λ_ m).hom ≫ (ρ_ m).inv
      bicategory
    · exact (StrongTrans.id (Pseudofunctor.id C)).naturality_id X
  naturality_comp f g := by
    apply Prod.ext
    · change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ (ρ_ (𝟙 c)).inv) =
          ((ρ_ (𝟙 b)).inv ▷ m) ≫ (α_ (𝟙 b) (𝟙 b) m).hom ≫
          (𝟙 b ◁ ((λ_ m).hom ≫ (ρ_ m).inv)) ≫ (α_ (𝟙 b) m (𝟙 c)).inv ≫
          (((λ_ m).hom ≫ (ρ_ m).inv) ▷ 𝟙 c) ≫ (α_ m (𝟙 c) (𝟙 c)).hom
      bicategory
    · exact (StrongTrans.id (Pseudofunctor.id C)).naturality_comp f g
end Bicategory.Prod

end CategoryTheory
