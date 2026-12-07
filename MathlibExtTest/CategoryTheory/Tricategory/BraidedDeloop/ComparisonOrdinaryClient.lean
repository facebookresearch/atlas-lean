/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Mu
import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Pentagonator

/-!
# The unitor and pentagonator comparisons of a braided delooping

Both components and their inverses have the canonical tricategorical endpoints.
Their naturality equations retain the ordered tensors and original pastings.
-/

noncomputable section

open CategoryTheory CategoryTheory.BraidedDeloop
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open CategoryTheory.MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
  {a b c d e : BraidedDeloop C}

example (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc (B := BraidedDeloop C) f g ≅ 𝟙 (f ≫ g) := Mu.unitor C f g

example (f : a ⟶ b) (g : b ⟶ c) :
    𝟙 (f ≫ g) ⟶ TricategoryData.unitSrc (B := BraidedDeloop C) f g := (Mu.unitor C f g).inv

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    Bicategory.whiskerLeft (tensor₂ u₁ u₂) (Mu.unitor C f' g').hom ≫
        TricategoryData.unitTgtNat (B := BraidedDeloop C) u₁ u₂ =
      TricategoryData.unitSrcNat (B := BraidedDeloop C) u₁ u₂ ≫
        Bicategory.whiskerRight (Mu.unitor C f g).hom (tensor₂ u₁ u₂) :=
  Mu.unitor_naturality C u₁ u₂

example (f : a ⟶ b) (g : b ⟶ c) :
    HEq (Mu.unitor C f g)
      (CategoryTheory.monoidalIso
        (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
          ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)) :=
  Mu.unitor_iso_heq C f g

example (f : a ⟶ b) (g : b ⟶ c) :
    HEq (Mu.unitor C f g).hom
      ((CategoryTheory.monoidalIso
        (((𝟙_ C : C) ⊗ (𝟙_ C : C)) ⊗
          ((𝟙_ C : C) ⊗ ((𝟙_ C : C) ⊗ (𝟙_ C : C)))) (𝟙_ C : C)).hom) :=
  Mu.unitor_hom_heq C f g

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc f g h i ≅ pentTgt f g h i := Pentagonator.pentagonator C a b c d e f g h i

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentTgt f g h i ⟶ pentSrc f g h i :=
  (Pentagonator.pentagonator C a b c d e f g h i).inv

example {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    Bicategory.whiskerLeft (tensor₂ (tensor₂ (tensor₂ u₁ u₂) u₃) u₄)
        (Pentagonator.pentagonator C a b c d e f' g' h' i').hom ≫
        TricategoryData.pentTgtNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄ =
      TricategoryData.pentSrcNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄ ≫
        Bicategory.whiskerRight (Pentagonator.pentagonator C a b c d e f g h i).hom
          (tensor₂ u₁ (tensor₂ u₂ (tensor₂ u₃ u₄))) :=
  Pentagonator.pentagonator_naturality C u₁ u₂ u₃ u₄

example (f g h i : e ⟶ e) :
    HEq (Pentagonator.pentagonator C e e e e e f g h i)
      (MonoidalCategory.tensorIso (MonoidalCategory.leftUnitor (𝟙_ C : C))
        ((MonoidalCategory.tensorIso (Iso.refl (𝟙_ C : C))
          (MonoidalCategory.leftUnitor (𝟙_ C : C))).trans
          (MonoidalCategory.leftUnitor (𝟙_ C : C)))) :=
  Pentagonator.pentagonator_iso_heq C e f g h i
