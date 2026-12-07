/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Cells

/-!
# Comparisons of the strict-wrapper tricategory cells

For a strict 3-category `C`, these examples state the exported comparisons on
`AsTricategory C`:

* the left unitor comparison `λ` between `lUnitSrc f g` and `lUnitTgt f g`,
* the right unitor comparison `ρ` between `rUnitSrc f g` and `rUnitTgt f g`,
* the unit comparison `μ` between `unitSrc f g` and `𝟙 (f ≫ g)`,
* the pentagonator between `pentSrc f g h i` and `pentTgt f g h i`,

each modification equation in the exported direction, and the canonical
`TricategoryCells (AsTricategory C)` assembled from those four families.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open CategoryTheory.StrictThreeCategory
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open scoped Bicategory TricategoryStruct TricategoryData

namespace MathlibExtTest.StrictThreeCategory.ToTricategoryCellsImportIntegrity

universe u v w x

section Components

variable {C : StrictThreeCategory.{u, v, w, x}} {a b c d e : AsTricategory C}

example (f : a ⟶ b) (g : b ⟶ c) : lUnitSrc f g ≅ lUnitTgt f g :=
  LambdaRho.leftUnitorComp f g

example (f : a ⟶ b) (g : b ⟶ c) : rUnitSrc f g ≅ rUnitTgt f g :=
  LambdaRho.rightUnitorComp f g

example (f : a ⟶ b) (g : b ⟶ c) : unitSrc f g ≅ 𝟙 (f ≫ g) :=
  Mu.unitor f g

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc f g h i ≅ pentTgt f g h i :=
  Pentagonator.pentagonator f g h i

end Components

section Naturality

variable {C : StrictThreeCategory.{u, v, w, x}} {a b c d e : AsTricategory C}

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ◁ (LambdaRho.leftUnitorComp (C := C) f' g').hom ≫
        lUnitTgtNat u₁ u₂ =
      lUnitSrcNat u₁ u₂ ≫ (LambdaRho.leftUnitorComp (C := C) f g).hom ▷ (u₁ ⊗ₜ u₂) :=
  LambdaRho.leftUnitorComp_naturality u₁ u₂

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ◁ (LambdaRho.rightUnitorComp (C := C) f' g').hom ≫ rUnitTgtNat u₁ u₂ =
      rUnitSrcNat u₁ u₂ ≫
        (LambdaRho.rightUnitorComp (C := C) f g).hom ▷ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) :=
  LambdaRho.rightUnitorComp_naturality u₁ u₂

example {f f' : a ⟶ b} {g g' : b ⟶ c} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ◁ (Mu.unitor (C := C) f' g').hom ≫ unitTgtNat u₁ u₂ =
      unitSrcNat u₁ u₂ ≫ (Mu.unitor (C := C) f g).hom ▷ (u₁ ⊗ₜ u₂) :=
  Mu.unitor_naturality u₁ u₂

example {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ◁ (Pentagonator.pentagonator (C := C) f' g' h' i').hom ≫
        pentTgtNat u₁ u₂ u₃ u₄ =
      pentSrcNat u₁ u₂ u₃ u₄ ≫
        (Pentagonator.pentagonator (C := C) f g h i).hom ▷ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) :=
  Pentagonator.pentagonator_naturality u₁ u₂ u₃ u₄

end Naturality

section Assembly

example (C : StrictThreeCategory.{u, v, w, x}) : TricategoryCells (AsTricategory C) :=
  inferInstance

example (C : StrictThreeCategory.{u, v, w, x}) :
    (inferInstance : TricategoryCells (AsTricategory C)) = cellsTricategoryCells C :=
  rfl

end Assembly

end MathlibExtTest.StrictThreeCategory.ToTricategoryCellsImportIntegrity
