/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.Composition

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.IsBiequivalence

noncomputable section
namespace MathlibExtTest.Bicategory.InverseUnitComposition

universe u₁ v₁ w₁ u₂ v₂ w₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] {F : B ⥤ᵖ C}
  (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}

example (b : B) : (inversePseudofunctor hF).obj (F.obj b) ≌ b :=
  unitPointEquivalence hF b

example (f : b₀ ⟶ b₁) :
    (inversePseudofunctor hF).map (F.map f) ≫ (unitPointEquivalence hF b₁).hom ≅
      (unitPointEquivalence hF b₀).hom ≫ f :=
  unitNaturalityIso hF f

example (f : b₀ ⟶ b₁) :
    F.map₂ (unitNaturalityIso hF f).hom = (unitNaturalityImageIso hF f).hom :=
  unitNaturalityIso_hom_map hF f

example (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    let P := F.comp (inversePseudofunctor hF)
    let I := Pseudofunctor.id B
    let s₀ := (unitPointEquivalence hF b₀).hom
    let s₁ := (unitPointEquivalence hF b₁).hom
    let s₂ := (unitPointEquivalence hF b₂).hom
    (unitNaturalityIso hF (f ≫ g)).hom ≫ (s₀ ◁ (I.mapComp f g).hom) =
      ((P.mapComp f g).hom ▷ s₂) ≫ (α_ (P.map f) (P.map g) s₂).hom ≫
        (P.map f ◁ (unitNaturalityIso hF g).hom) ≫ (α_ (P.map f) s₁ (I.map g)).inv ≫
        ((unitNaturalityIso hF f).hom ▷ I.map g) ≫ (α_ s₀ (I.map f) (I.map g)).hom :=
  unitNaturalityIso_comp hF f g

#print axioms CategoryTheory.Bicategory.SpecifiedEquivalence.imageTransportCounit_comp_of_iso
#print axioms CategoryTheory.Pseudofunctor.IsBiequivalence.unitNaturalityIso_comp

end MathlibExtTest.Bicategory.InverseUnitComposition
