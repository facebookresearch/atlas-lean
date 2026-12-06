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
import MathlibExt.CategoryTheory.Bicategory.Pasting.CompositorUnit
import MathlibExt.CategoryTheory.Bicategory.Pasting.SeamCancellation
import MathlibExt.CategoryTheory.Bicategory.Pasting.SevenIso
import MathlibExt.CategoryTheory.Bicategory.TwoSquarePasting
import MathlibExt.CategoryTheory.Bicategory.ThreeSquarePasting
import MathlibExt.CategoryTheory.Iso.CategoryTransport
import MathlibExt.CategoryTheory.Iso.CategoryTransport.Projections
import MathlibExtTest.CategoryTheory.Bicategory.Pasting.NaturalityTests
import MathlibExtTest.CategoryTheory.Bicategory.Pasting.UnitRegression

/-!
# Public imports of naturality pasting and chosen-cap comparisons

The original naturality and unit regression modules remain complete imports.
These additional clients cover the endpoint, counit and category-dictionary
interfaces, keeping arbitrary comparisons and their original inverse directions.
-/

open CategoryTheory Bicategory Category
open scoped Bicategory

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

section CompositorUnit

variable {a b c : B} {u₀ v₀ : a ⟶ b} {s t : b ⟶ c} {q : a ⟶ c}
  (su : v₀ ≅ u₀) (st : t ≅ s) (K : q ≅ u₀ ≫ s)

example :
    (K.hom ▷ 𝟙 c) ≫ (α_ u₀ s (𝟙 c)).hom ≫
        u₀ ◁ ((ρ_ s).hom ≫ st.inv ≫ (λ_ t).inv) ≫
        (α_ u₀ (𝟙 b) t).inv ≫
        ((ρ_ u₀).hom ≫ su.inv ≫ (λ_ v₀).inv) ▷ t ≫
        (α_ (𝟙 a) v₀ t).hom =
      (ρ_ q).hom ≫ K.hom ≫ (su.inv ▷ s) ≫
        (v₀ ◁ st.inv) ≫ (λ_ (v₀ ≫ t)).inv :=
  Pseudofunctor.copyHom_compositor_unit_word su st K

end CompositorUnit

section ChosenCounit

variable {a b c d : B} (p : a ⟶ b) (q : b ⟶ a) (ε : q ≫ p ≅ 𝟙 b)
  {L : b ⟶ c} {U : a ⟶ c} (Ω : U ≅ p ≫ L)
  (t : c ⟶ d) {V : b ⟶ d} (K : L ≫ t ≅ V)

example :
    whiskerRightIso
        ((λ_ L).symm ≪≫ whiskerRightIso ε.symm L ≪≫
          α_ q p L ≪≫ whiskerLeftIso q Ω.symm) t ≪≫
      α_ q U t ≪≫
      whiskerLeftIso q
        (whiskerRightIso Ω t ≪≫ α_ p L t ≪≫ whiskerLeftIso p K) ≪≫
      (α_ q p V).symm ≪≫ whiskerRightIso ε V ≪≫ λ_ V = K :=
  counit_seam_cancel p q ε Ω t K

end ChosenCounit

section SevenFactors

variable {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : B}
  {f₁ g₁ : a₀ ⟶ a₁} {f₂ g₂ : a₁ ⟶ a₂} {f₃ g₃ : a₂ ⟶ a₃}
  {f₄ g₄ : a₃ ⟶ a₄} {f₅ g₅ : a₄ ⟶ a₅} {f₆ g₆ : a₅ ⟶ a₆}
  {f₇ g₇ : a₆ ⟶ a₇}
  (e₁ : f₁ ≅ g₁) (e₂ : f₂ ≅ g₂) (e₃ : f₃ ≅ g₃) (e₄ : f₄ ≅ g₄)
  (e₅ : f₅ ≅ g₅) (e₆ : f₆ ≅ g₆) (e₇ : f₇ ≅ g₇)

example :
    (((((f₁ ≫ f₂) ≫ f₃) ≫ f₄) ≫ f₅) ≫ f₆) ≫ f₇ ≅
      (((((g₁ ≫ g₂) ≫ g₃) ≫ g₄) ≫ g₅) ≫ g₆) ≫ g₇ :=
  compSevenIso e₁ e₂ e₃ e₄ e₅ e₆ e₇

end SevenFactors

section FlexibleSquares

variable {x₀ x₁ x₂ y₀ y₁ y₂ : B}
  (v₀ : x₀ ⟶ y₀) (v₁ : x₁ ⟶ y₁) (v₂ : x₂ ⟶ y₂)
  (p : x₀ ⟶ x₁) (q : x₁ ⟶ x₂) (p₁ : y₀ ⟶ y₁) (q₁ : y₁ ⟶ y₂)
  (s₁ : v₀ ≫ p₁ ⟶ p ≫ v₁) (s₂ : v₁ ≫ q₁ ⟶ q ≫ v₂)

example :
    (α_ v₀ p₁ q₁).inv ≫ s₁ ▷ q₁ ≫ (α_ p v₁ q₁).hom ≫
        p ◁ s₂ ≫ (α_ p q v₂).inv =
      𝟙 (v₀ ≫ p₁ ≫ q₁) ⊗≫ s₁ ▷ q₁ ⊗≫ p ◁ s₂ ⊗≫ 𝟙 ((p ≫ q) ≫ v₂) :=
  TwoSquarePasting.rightAssociated v₀ v₁ v₂ p q p₁ q₁ s₁ s₂

#check ThreeSquarePasting.rightAssociated
#check ThreeSquarePasting.middleReplacement

end FlexibleSquares

section CategoryDictionaries

universe vC uC

variable {C C' : Type uC} {cC : Category.{vC} C} {cC' : Category.{vC} C'}
  {X Y Z : C} {X' Y' Z' : C'}
  (hC : C = C') (hCategory : HEq cC cC')
  (hX : HEq X X') (hY : HEq Y Y') (hZ : HEq Z Z')
  {I : @Iso C cC X Y} {J : @Iso C cC Y Z}
  {K : @Iso C' cC' X' Y'} {L : @Iso C' cC' Y' Z'}
  (hI : HEq I K) (hJ : HEq J L)

example : HEq (@Iso.trans C cC X Y Z I J) (@Iso.trans C' cC' X' Y' Z' K L) :=
  heq_iso_trans_categories hC hCategory hX hY hZ hI hJ

example : HEq I.hom K.hom :=
  heq_iso_hom_categories hC hCategory hX hY hI

example : HEq I.inv K.inv :=
  heq_iso_inv_categories hC hCategory hX hY hI

end CategoryDictionaries

end MathlibExtTest.Bicategory.Pasting.CompleteImportIntegrity

#print axioms CategoryTheory.Bicategory.twoFactorNaturalityIso_hom_congr
#print axioms CategoryTheory.Pseudofunctor.map_threeFactorNaturalityIso
#print axioms CategoryTheory.Bicategory.unitNaturalityIso_comp
#print axioms CategoryTheory.Bicategory.counit_seam_cancel
