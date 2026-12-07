/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Conjugate.Prove
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ConjugateNaturality

/-!
# Clients of the conjugate rule base

These examples use the conjugate rule base, its normalizer and the native
pseudofunctor conjugate comparisons through ordinary imports. Source and
target bicategories have independent object, one-cell and two-cell universes.
The mapped adjunctions are the actual images of the original adjunctions, so
the identity and composition constraints of the pseudofunctor stay explicit.
-/

namespace CategoryTheory.Bicategory.Conjugate.MappedRuleBaseClient

open CategoryTheory Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The inverse compositor is conjugated to the forward compositor of the
right adjoints, by flipping the forward compositor equation. -/
example (F : A ⥤ᵖ D) {a b c : A} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    (adjf : f ⊣ f') (adjg : g ⊣ g') :
    conjugateEquiv (F.mapAdjunction (adjf.comp adjg))
        ((F.mapAdjunction adjf).comp (F.mapAdjunction adjg)) (F.mapComp f g).inv =
      (F.mapComp g' f').hom :=
  inv_of' _ _ (F.mapComp f g) (F.mapComp g' f') (Pseudofunctor.conjugate_mapComp F adjf adjg)

/-- A composite of two mapped two-cells is conjugated in two steps through
the actual intermediate mapped adjunction. -/
example (F : A ⥤ᵖ D) {c d : A} {l₁ l₂ l₃ : c ⟶ d} {r₁ r₂ r₃ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) (α : l₂ ⟶ l₁) (β : l₃ ⟶ l₂) :
    conjugateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₃) (F.map₂ β ≫ F.map₂ α) =
      F.map₂ (conjugateEquiv adj₁ adj₂ α) ≫ F.map₂ (conjugateEquiv adj₂ adj₃ β) :=
  step_comp (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) (F.mapAdjunction adj₃)
    (F.map₂ α) (F.map₂ β) (F.conjugate_map₂ adj₁ adj₂ α) (F.conjugate_map₂ adj₂ adj₃ β)

/-- The conjugate of a mapped two-cell is the native mapped cap word, with
the identity and compositor corrections of both mapped adjunctions. -/
example (F : A ⥤ᵖ D) {a b : A} {l₀ l₁ : a ⟶ b} {r₀ r₁ : b ⟶ a}
    (J₀ : l₀ ⊣ r₀) (J₁ : l₁ ⊣ r₁) (α : l₁ ⟶ l₀) :
    conjugateEquiv (F.mapAdjunction J₀) (F.mapAdjunction J₁) (F.map₂ α) =
      (ρ_ (F.map r₀)).inv ≫
        F.map r₀ ◁ ((F.mapId a).inv ≫ F.map₂ J₁.unit ≫
          (F.mapComp l₁ r₁).hom) ≫
        F.map r₀ ◁ (F.map₂ α ▷ F.map r₁) ≫
        (α_ (F.map r₀) (F.map l₀) (F.map r₁)).inv ≫
        ((F.mapComp r₀ l₀).inv ≫ F.map₂ J₀.counit ≫
          (F.mapId b).hom) ▷ F.map r₁ ≫
        (λ_ (F.map r₁)).hom :=
  (F.conjugate_map₂ J₀ J₁ α).trans (F.map_conjugateEquiv_caps_native J₀ J₁ α)

/-- The native comparison gives the inverse conjugate isomorphism of mapped
right adjoints, the same equation as the rule-base lemma
`Pseudofunctor.conjugate_map₂Iso_symm`. -/
example (F : A ⥤ᵖ D) {a b : A} {l₀ l₁ : a ⟶ b} {r₀ r₁ : b ⟶ a}
    (J₀ : l₀ ⊣ r₀) (J₁ : l₁ ⊣ r₁) (i : r₀ ≅ r₁) :
    (conjugateIsoEquiv (F.mapAdjunction J₀) (F.mapAdjunction J₁)).symm (F.map₂Iso i) =
      F.map₂Iso ((conjugateIsoEquiv J₀ J₁).symm i) :=
  (F.map_conjugateIsoEquiv_symm_native J₀ J₁ i).symm

/-- The normalizer pushes a conjugate through a left whiskering of mapped
adjunctions and then through the mapped two-cell. -/
example (F : A ⥤ᵖ D) {a b c : A} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ l₂' : b ⟶ c} {r₂ r₂' : c ⟶ b} (adj₂ : l₂ ⊣ r₂) (adj₂' : l₂' ⊣ r₂')
    (φ : l₂' ⟶ l₂) :
    conjugateEquiv ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂))
        ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂')) (F.map l₁ ◁ F.map₂ φ) =
      F.map₂ (conjugateEquiv adj₂ adj₂' φ) ▷ F.map r₁ := by
  conjugate

end CategoryTheory.Bicategory.Conjugate.MappedRuleBaseClient
