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

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Composition formulas for binary biproducts

In a category with zero morphisms, each chosen binary biproduct has universal maps desc(f,g)
out of its two factors and lift(g,h) into them. Postcomposition distributes over desc, and
precomposition distributes over lift.

For two binary biproducts, a morphism with four entries fᵢⱼ can be constructed either by
taking a desc of two lifts or a lift of two descs. The two expressions agree by their
injection and projection equations. Each statement requires only its specified binary
biproducts; no preadditive structure is assumed.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- **Postcomposition of a biproduct copairing.** Let $\mathcal C$ be a category with zero morphisms
and a chosen binary biproduct $X\oplus Y$. For maps $f:X\to Z$, $g:Y\to Z$ and $h:Z\to W$, the
copairing satisfies $h\circ[f,g]=[h\circ f,h\circ g]$.

Source: derived here. -/
@[simp, reassoc]
lemma biprod.desc_comp {X Y Z W : C} [HasBinaryBiproduct X Y]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    biprod.desc f g ≫ h = biprod.desc (f ≫ h) (g ≫ h) := by
  apply biprod.hom_ext' _ _
  all_goals simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc,
    biprod.inl_desc, biprod.inr_desc]

/-- **Precomposition of a biproduct pairing.** Let $\mathcal C$ be a category with zero morphisms
and a chosen binary biproduct $Z\oplus W$. For maps $f:X\to Y$, $g:Y\to Z$ and $h:Y\to W$, the
pairing satisfies $\binom{g}{h}\circ f=\binom{g\circ f}{h\circ f}$.

Source: derived here. -/
@[simp, reassoc]
lemma biprod.comp_lift {X Y Z W : C} [HasBinaryBiproduct Z W]
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Y ⟶ W) :
    f ≫ biprod.lift g h = biprod.lift (f ≫ g) (f ≫ h) := by
  apply biprod.hom_ext _ _
  all_goals simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd]

/-- **Equivalent constructions of a biproduct matrix.** Let $\mathcal C$ be a category with zero
morphisms and chosen binary biproducts $X_1\oplus X_2$ and $Y_1\oplus Y_2$. For maps
$f_{ij}:X_i\to Y_j$ with $i,j\in\{1,2\}$, pairing the two copairings equals copairing the two
pairings: $\left[\binom{f_{11}}{f_{12}},\binom{f_{21}}{f_{22}}\right]
=\binom{[f_{11},f_{21}]}{[f_{12},f_{22}]}$. Both constructions have the same four
injection-to-projection entries.

Source: derived here. -/
lemma biprod.desc_lift_lift {X₁ X₂ Y₁ Y₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂]
    (f₁₁ : X₁ ⟶ Y₁) (f₁₂ : X₁ ⟶ Y₂) (f₂₁ : X₂ ⟶ Y₁) (f₂₂ : X₂ ⟶ Y₂) :
    biprod.desc (biprod.lift f₁₁ f₁₂) (biprod.lift f₂₁ f₂₂) =
      biprod.lift (biprod.desc f₁₁ f₂₁) (biprod.desc f₁₂ f₂₂) := by
  apply biprod.hom_ext' _ _
  all_goals simp only [biprod.comp_lift, biprod.inl_desc, biprod.inr_desc]

end CategoryTheory.Limits
