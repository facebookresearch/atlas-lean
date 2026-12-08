/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Heterogeneous transport of pseudofunctor triangles

Equality of the endpoint pseudofunctors identifies their hom categories.
Heterogeneous equality of the whole transformations and modification
isomorphisms then preserves comparison squares and tetrahedral coherence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.ScalarTriangleTransport

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- Heterogeneous retyping of the endpoints, transformations and modification isomorphisms
preserves the comparison square. -/
theorem comparison_of_heq
    {F₀ F₁ F₂ G₀ G₁ G₂ : A ⥤ᵖ B}
    (h₀ : G₀ = F₀) (h₁ : G₁ = F₁) (h₂ : G₂ = F₂)
    {f₀₁ g₀₁ : F₀ ⟶ F₁} {f₁₂ g₁₂ : F₁ ⟶ F₂} {f₀₂ g₀₂ : F₀ ⟶ F₂}
    {f₀₁' g₀₁' : G₀ ⟶ G₁} {f₁₂' g₁₂' : G₁ ⟶ G₂} {f₀₂' g₀₂' : G₀ ⟶ G₂}
    (hf₀₁ : HEq f₀₁' f₀₁) (hf₁₂ : HEq f₁₂' f₁₂) (hf₀₂ : HEq f₀₂' f₀₂)
    (hg₀₁ : HEq g₀₁' g₀₁) (hg₁₂ : HEq g₁₂' g₁₂) (hg₀₂ : HEq g₀₂' g₀₂)
    {c₀₁ : f₀₁ ≅ g₀₁} {c₁₂ : f₁₂ ≅ g₁₂} {c₀₂ : f₀₂ ≅ g₀₂}
    {c₀₁' : f₀₁' ≅ g₀₁'} {c₁₂' : f₁₂' ≅ g₁₂'} {c₀₂' : f₀₂' ≅ g₀₂'}
    {tF : f₀₁ ≫ f₁₂ ≅ f₀₂} {tG : g₀₁ ≫ g₁₂ ≅ g₀₂}
    {tF' : f₀₁' ≫ f₁₂' ≅ f₀₂'} {tG' : g₀₁' ≫ g₁₂' ≅ g₀₂'}
    (hc₀₁ : HEq c₀₁' c₀₁) (hc₁₂ : HEq c₁₂' c₁₂) (hc₀₂ : HEq c₀₂' c₀₂)
    (htF : HEq tF' tF) (htG : HEq tG' tG)
    (h : c₀₁.hom ▷ f₁₂ ≫ g₀₁ ◁ c₁₂.hom ≫ tG.hom = tF.hom ≫ c₀₂.hom) :
    c₀₁'.hom ▷ f₁₂' ≫ g₀₁' ◁ c₁₂'.hom ≫ tG'.hom = tF'.hom ≫ c₀₂'.hom := by
  cases h₀
  cases h₁
  cases h₂
  have hf01 : f₀₁' = f₀₁ := eq_of_heq hf₀₁
  have hf12 : f₁₂' = f₁₂ := eq_of_heq hf₁₂
  have hf02 : f₀₂' = f₀₂ := eq_of_heq hf₀₂
  have hg01 : g₀₁' = g₀₁ := eq_of_heq hg₀₁
  have hg12 : g₁₂' = g₁₂ := eq_of_heq hg₁₂
  have hg02 : g₀₂' = g₀₂ := eq_of_heq hg₀₂
  cases hf01
  cases hf12
  cases hf02
  cases hg01
  cases hg12
  cases hg02
  have hc01 : c₀₁' = c₀₁ := eq_of_heq hc₀₁
  have hc12 : c₁₂' = c₁₂ := eq_of_heq hc₁₂
  have hc02 : c₀₂' = c₀₂ := eq_of_heq hc₀₂
  have htf : tF' = tF := eq_of_heq htF
  have htg : tG' = tG := eq_of_heq htG
  rw [hc01, hc12, hc02, htf, htg]
  exact h

/-- Heterogeneous retyping of all four endpoints, six transformations and four triangles
preserves tetrahedral coherence. -/
theorem tetrahedron_of_heq
    {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : A ⥤ᵖ B}
    (h₀ : G₀ = F₀) (h₁ : G₁ = F₁) (h₂ : G₂ = F₂) (h₃ : G₃ = F₃)
    {f₀₁ : F₀ ⟶ F₁} {f₁₂ : F₁ ⟶ F₂} {f₂₃ : F₂ ⟶ F₃}
    {f₀₂ : F₀ ⟶ F₂} {f₁₃ : F₁ ⟶ F₃} {f₀₃ : F₀ ⟶ F₃}
    {g₀₁ : G₀ ⟶ G₁} {g₁₂ : G₁ ⟶ G₂} {g₂₃ : G₂ ⟶ G₃}
    {g₀₂ : G₀ ⟶ G₂} {g₁₃ : G₁ ⟶ G₃} {g₀₃ : G₀ ⟶ G₃}
    (he₀₁ : HEq g₀₁ f₀₁) (he₁₂ : HEq g₁₂ f₁₂) (he₂₃ : HEq g₂₃ f₂₃)
    (he₀₂ : HEq g₀₂ f₀₂) (he₁₃ : HEq g₁₃ f₁₃) (he₀₃ : HEq g₀₃ f₀₃)
    {t₀₁₂ : f₀₁ ≫ f₁₂ ≅ f₀₂} {t₁₂₃ : f₁₂ ≫ f₂₃ ≅ f₁₃}
    {t₀₁₃ : f₀₁ ≫ f₁₃ ≅ f₀₃} {t₀₂₃ : f₀₂ ≫ f₂₃ ≅ f₀₃}
    {u₀₁₂ : g₀₁ ≫ g₁₂ ≅ g₀₂} {u₁₂₃ : g₁₂ ≫ g₂₃ ≅ g₁₃}
    {u₀₁₃ : g₀₁ ≫ g₁₃ ≅ g₀₃} {u₀₂₃ : g₀₂ ≫ g₂₃ ≅ g₀₃}
    (ht₀₁₂ : HEq u₀₁₂ t₀₁₂) (ht₁₂₃ : HEq u₁₂₃ t₁₂₃)
    (ht₀₁₃ : HEq u₀₁₃ t₀₁₃) (ht₀₂₃ : HEq u₀₂₃ t₀₂₃)
    (h : t₀₁₂.hom ▷ f₂₃ ≫ t₀₂₃.hom =
      (α_ f₀₁ f₁₂ f₂₃).hom ≫ f₀₁ ◁ t₁₂₃.hom ≫ t₀₁₃.hom) :
    u₀₁₂.hom ▷ g₂₃ ≫ u₀₂₃.hom =
      (α_ g₀₁ g₁₂ g₂₃).hom ≫ g₀₁ ◁ u₁₂₃.hom ≫ u₀₁₃.hom := by
  cases h₀
  cases h₁
  cases h₂
  cases h₃
  have h01 : g₀₁ = f₀₁ := eq_of_heq he₀₁
  have h12 : g₁₂ = f₁₂ := eq_of_heq he₁₂
  have h23 : g₂₃ = f₂₃ := eq_of_heq he₂₃
  have h02 : g₀₂ = f₀₂ := eq_of_heq he₀₂
  have h13 : g₁₃ = f₁₃ := eq_of_heq he₁₃
  have h03 : g₀₃ = f₀₃ := eq_of_heq he₀₃
  cases h01
  cases h12
  cases h23
  cases h02
  cases h13
  cases h03
  have h012 : u₀₁₂ = t₀₁₂ := eq_of_heq ht₀₁₂
  have h123 : u₁₂₃ = t₁₂₃ := eq_of_heq ht₁₂₃
  have h013 : u₀₁₃ = t₀₁₃ := eq_of_heq ht₀₁₃
  have h023 : u₀₂₃ = t₀₂₃ := eq_of_heq ht₀₂₃
  rw [h012, h123, h013, h023]
  exact h

end CategoryTheory.Pseudofunctor.ScalarTriangleTransport
