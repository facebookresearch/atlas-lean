/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-!
# Native fivefold composition of bicategorical adjunctions

Compose five actual native adjunctions, then reassociate only the forward
1-cell with the canonical bicategorical coherence iso. The inverse remains
the original right-bracketed reverse word. The selected unit/counit are
those of native composition followed by native ofIsoLeft transport, and
both individual triangle laws are retained by those existing constructions.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]
variable {a b c d e z : C}
variable {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {i : d ⟶ e} {j : e ⟶ z}
variable {f' : b ⟶ a} {g' : c ⟶ b} {h' : d ⟶ c} {i' : e ⟶ d} {j' : z ⟶ e}

/-- The canonical reassociation of the five displayed original forward factors. -/
def reassociateFive (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    ((((f ≫ g) ≫ h) ≫ i) ≫ j) ≅ f ≫ g ≫ h ≫ i ≫ j :=
  Iso.refl ((((f ≫ g) ≫ h) ≫ i) ≫ j) ≪⊗≫ Iso.refl (f ≫ g ≫ h ≫ i ≫ j)

/-- Fivefold native composition, keeping its selected reverse word and both triangles. -/
def comp₅ (F : f ⊣ f') (G : g ⊣ g') (H : h ⊣ h') (I : i ⊣ i') (J : j ⊣ j') :
    (f ≫ g ≫ h ≫ i ≫ j) ⊣ (j' ≫ i' ≫ h' ≫ g' ≫ f') :=
  ((((F.comp G).comp H).comp I).comp J).ofIsoLeft (reassociateFive f g h i j)

/-- Whole selected unit, including the actual final forward reassociation. -/
theorem comp₅_unit (F : f ⊣ f') (G : g ⊣ g') (H : h ⊣ h') (I : i ⊣ i') (J : j ⊣ j') :
    (comp₅ F G H I J).unit =
      compUnit (((F.comp G).comp H).comp I) J ≫
        (reassociateFive f g h i j).hom ▷ (j' ≫ i' ≫ h' ≫ g' ≫ f') := rfl

/-- Whole selected counit of the very same transported composite adjunction. -/
theorem comp₅_counit (F : f ⊣ f') (G : g ⊣ g') (H : h ⊣ h') (I : i ⊣ i') (J : j ⊣ j') :
    (comp₅ F G H I J).counit =
      (j' ≫ i' ≫ h' ≫ g' ≫ f') ◁ (reassociateFive f g h i j).inv ≫
        compCounit (((F.comp G).comp H).comp I) J := rfl

end CategoryTheory.Bicategory.Adjunction
