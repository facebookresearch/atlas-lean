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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Bicategory adjunction operations

Neutral operations on bicategorical adjunctions used by both the conjugate
normalizer and tricategory adjunction APIs. This module contains transport
along an isomorphism of the left adjoint, the componentwise product of two
adjunctions, a compatibility abbreviation, and the right-bracketed triple
composite. No conjugate-specific theorems or tactic registrations live here.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Adjunction

open CategoryTheory Category Bicategory

universe w v u w₂ v₂ u₂

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g : b ⟶ a}

/-- Transport an adjunction along an isomorphism of its left adjoint.
The unit is postcomposed with the isomorphism whiskered on the right,
the counit is precomposed with the inverse whiskered on the left.
This re-brackets a composite adjunction so the normalizer can peel one layer
at a time. -/
@[simps unit counit]
def ofIsoLeft (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := by
    have key : leftZigzag (adj.unit ≫ e.hom ▷ g) (g ◁ e.inv ≫ adj.counit)
        = 𝟙 a ◁ e.inv ≫ leftZigzag adj.unit adj.counit ≫ e.hom ▷ 𝟙 b := by
      simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
        Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom,
        id_whiskerRight, Category.comp_id, Category.assoc,
        comp_whiskerRight, whiskerLeft_comp]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange,
        ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    rw [key, adj.left_triangle]
    simp only [Category.assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]
    bicategory
  right_triangle := by
    have key : rightZigzag (adj.unit ≫ e.hom ▷ g) (g ◁ e.inv ≫ adj.counit)
        = rightZigzag adj.unit adj.counit := by
      simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso,
        Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom,
        id_whiskerRight, Category.id_comp, Category.assoc,
        comp_whiskerRight, whiskerLeft_comp]
      rw [associator_inv_naturality_middle_assoc]
      iterate 4
        try simp only [← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp_assoc,
          Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    rw [key, adj.right_triangle]

/-- Product of two adjunctions in a product bicategory, componentwise.

This is the canonical construction; `prod` is a compatibility abbreviation
preserving the same definition and generated `simps` family (`prodAdj_unit`,
`prodAdj_counit`). The componentwise units and counits are paired, and the
triangle identities are proved componentwise via `Prod.ext`. -/
@[simps unit counit]
def prodAdj {P : Type u} [Bicategory.{w, v} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
    {a₁ b₁ : P} {a₂ b₂ : Q} {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ a₁}
    {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ a₂}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    @Bicategory.Adjunction (P × Q) _ (a₁, a₂) (b₁, b₂) (f₁, f₂) (g₁, g₂) where
  unit := (adj₁.unit, adj₂.unit)
  counit := (adj₁.counit, adj₂.counit)
  left_triangle := by
    apply Prod.ext
    · simp only [prod_id, prod_comp, CategoryTheory.prod_Hom, prod_leftUnitor_hom_fst,
        prod_rightUnitor_inv_fst, prod_leftUnitor_hom_snd, prod_rightUnitor_inv_snd,
        leftZigzag, bicategoricalComp]
      exact adj₁.left_triangle
    · simp only [prod_id, prod_comp, CategoryTheory.prod_Hom, prod_leftUnitor_hom_fst,
        prod_rightUnitor_inv_fst, prod_leftUnitor_hom_snd, prod_rightUnitor_inv_snd,
        leftZigzag, bicategoricalComp]
      exact adj₂.left_triangle
  right_triangle := by
    apply Prod.ext
    · simp only [prod_id, prod_comp, CategoryTheory.prod_Hom, prod_rightUnitor_hom_fst,
        prod_leftUnitor_inv_fst, prod_rightUnitor_hom_snd, prod_leftUnitor_inv_snd,
        rightZigzag, bicategoricalComp]
      exact adj₁.right_triangle
    · simp only [prod_id, prod_comp, CategoryTheory.prod_Hom, prod_rightUnitor_hom_fst,
        prod_leftUnitor_inv_fst, prod_rightUnitor_hom_snd, prod_leftUnitor_inv_snd,
        rightZigzag, bicategoricalComp]
      exact adj₂.right_triangle

/-- Compatibility abbreviation for `prodAdj`, preserving the shorter name for compatibility.

`prodAdj` is canonical; `prod` is an alias with identical definition and
generated projection lemmas, retained for downstream compatibility. -/
abbrev prod := @prodAdj

/-- Right-bracketed triple composite of adjunctions. -/
def comp₃ {a b c d : B} {A : a ⟶ b} {A' : b ⟶ a} {B' : b ⟶ c} {B'' : c ⟶ b}
    {D : c ⟶ d} {D' : d ⟶ c}
    (adjA : A ⊣ A') (adjB : B' ⊣ B'') (adjD : D ⊣ D') :
    (A ≫ B' ≫ D) ⊣ (D' ≫ B'' ≫ A') :=
  ((adjA.comp adjB).comp adjD).ofIsoLeft (α_ A B' D)

section Composition

variable {c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- The native composite unit, expressed with its actual original structural factors. -/
theorem compUnit_eq_explicit (J₁ : f₁ ⊣ g₁) (J₂ : f₂ ⊣ g₂) :
    compUnit J₁ J₂ =
      J₁.unit ≫ f₁ ◁ (λ_ g₁).inv ≫ f₁ ◁ (J₂.unit ▷ g₁) ≫
        f₁ ◁ (α_ f₂ g₂ g₁).hom ≫ (α_ f₁ f₂ (g₂ ≫ g₁)).inv := by
  dsimp only [compUnit, bicategoricalComp]
  bicategory

/-- The independent native composite counit retains its original cap and structural factors. -/
theorem compCounit_eq_explicit (J₁ : f₁ ⊣ g₁) (J₂ : f₂ ⊣ g₂) :
    compCounit J₁ J₂ =
      (α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫ g₂ ◁ (α_ g₁ f₁ f₂).inv ≫
        g₂ ◁ (J₁.counit ▷ f₂) ≫ g₂ ◁ (λ_ f₂).hom ≫ J₂.counit := by
  dsimp only [compCounit, bicategoricalComp]
  bicategory

end Composition

end CategoryTheory.Bicategory.Adjunction
