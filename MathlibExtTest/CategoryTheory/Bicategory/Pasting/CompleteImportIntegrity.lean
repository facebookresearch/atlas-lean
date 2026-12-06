/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
import MathlibExt.CategoryTheory.Bicategory.Pasting.Compatibility
import MathlibExt.CategoryTheory.Bicategory.Pasting.EndpointIsoCongruence
import MathlibExt.CategoryTheory.Bicategory.Pasting.EndpointCongruence
import MathlibExt.CategoryTheory.Bicategory.Pasting.Unit
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
import MathlibExtTest.CategoryTheory.Bicategory.Pasting.NaturalityTests
import MathlibExtTest.CategoryTheory.Bicategory.Pasting.UnitRegression

/-!
# Public imports of naturality pasting and chosen-cap comparisons

The original naturality and unit regression modules remain complete imports.
These additional clients cover complete endpoint and pseudofunctor interfaces,
keeping arbitrary comparisons and their original inverse directions.
-/

open CategoryTheory Bicategory Category
open scoped Bicategory Pseudofunctor.StrongTrans

namespace MathlibExtTest.Bicategory.Pasting.CompleteImportIntegrity

noncomputable section

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section ChosenUnitCaps

variable {x y : B} {p q : x ⟶ y}
  {a : x ⟶ x} {b : y ⟶ y}
  (e : p ≅ q) (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y)

example :
    (e.hom ▷ b) ≫ (unitNaturalityIso q eA eB).hom =
      (unitNaturalityIso p eA eB).hom ≫ (a ◁ e.hom) :=
  unit_square_compatibility e eA eB

end ChosenUnitCaps

section ComponentEndpoints

variable {o₀ o₁ o₂ o₃ o₄ o₅ : B}
  {X : o₀ ⟶ o₁} {Y : o₂ ⟶ o₃} {Z : o₄ ⟶ o₅}
  {p₀ q₀ : o₀ ⟶ o₂} {p₁ q₁ : o₁ ⟶ o₃}
  {r₀ s₀ : o₂ ⟶ o₄} {r₁ s₁ : o₃ ⟶ o₅}
  (hp₀ : p₀ = q₀) (hp₁ : p₁ = q₁) (hr₀ : r₀ = s₀) (hr₁ : r₁ = s₁)
  (n₁ : X ≫ p₁ ≅ p₀ ≫ Y) (n₂ : Y ≫ r₁ ≅ r₀ ≫ Z)
  (m₁ : X ≫ q₁ ≅ q₀ ≫ Y) (m₂ : Y ≫ s₁ ≅ s₀ ≫ Z)
  (h₁ : HEq n₁ m₁) (h₂ : HEq n₂ m₂)

example : HEq (twoFactorNaturalityIso n₁ n₂) (twoFactorNaturalityIso m₁ m₂) :=
  twoFactorNaturalityIso_heq_of_factor_eqs hp₀ hp₁ hr₀ hr₁ n₁ n₂ m₁ m₂ h₁ h₂

example : HEq (twoFactorNaturalityIso n₁ n₂).hom
    (twoFactorNaturalityIso m₁ m₂).hom :=
  twoFactorNaturalityIso_hom_heq_of_factor_eqs hp₀ hp₁ hr₀ hr₁ n₁ n₂ m₁ m₂ h₁ h₂

end ComponentEndpoints

section PseudofunctorOperations

universe wA vA uA wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]

example (F : A ⥤ᵖ B) {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂Iso (α_ f g h) = F.assocRHS f g h :=
  F.map₂Iso_associator f g h

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {a b c : A}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp G).mapComp f g).hom =
      G.map₂ (F.mapComp f g).hom ≫ (G.mapComp (F.map f) (F.map g)).hom :=
  Pseudofunctor.comp_mapComp_hom_component F G f g

example (H : A ⥤ᵖ B) {F G : B ⥤ᵖ C} (η : F ⟶ G) :
    H.comp F ⟶ H.comp G :=
  Pseudofunctor.pfWhiskerLeft H η

example (H : A ⥤ᵖ B) {F G : B ⥤ᵖ C} {η θ : F ⟶ G}
    (Γ : η ⟶ θ) :
    Pseudofunctor.pfWhiskerLeft H η ⟶ Pseudofunctor.pfWhiskerLeft H θ :=
  Pseudofunctor.pfWhiskerLeftMod H Γ

end PseudofunctorOperations

end

end MathlibExtTest.Bicategory.Pasting.CompleteImportIntegrity

#print axioms CategoryTheory.Bicategory.twoFactorNaturalityIso_hom_congr
#print axioms CategoryTheory.Pseudofunctor.map_threeFactorNaturalityIso
#print axioms CategoryTheory.Bicategory.unitNaturalityIso_comp
#print axioms CategoryTheory.Pseudofunctor.pfWhiskerLeft
