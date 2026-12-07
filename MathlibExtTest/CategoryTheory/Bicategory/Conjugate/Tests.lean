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

import MathlibExt.CategoryTheory.Bicategory.Conjugate.Prove
/-!
# Regression tests for `conjugate`

Positive coverage for the bicategory-generic atoms, pseudofunctor rules,
and product rule. Tricategory atoms are excluded per task boundary.
-/

namespace CategoryTheory.Bicategory.Conjugate.Tests

open CategoryTheory Bicategory Pseudofunctor
open CategoryTheory.Bicategory.Conjugate

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

example {c d : B} {l : c ⟶ d} {r : d ⟶ c} (adj : l ⊣ r) :
    conjugateEquiv adj adj (𝟙 l) = 𝟙 r := by conjugate

example {a b c : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ l₂' : b ⟶ c} {r₂ r₂' : c ⟶ b} (adj₂ : l₂ ⊣ r₂) (adj₂' : l₂' ⊣ r₂') (φ : l₂' ⟶ l₂) :
    conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂') (l₁ ◁ φ)
      = conjugateEquiv adj₂ adj₂' φ ▷ r₁ := by conjugate

example {a b c : B} {l₁ l₁' : a ⟶ b} {r₁ r₁' : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₁' : l₁' ⊣ r₁')
    {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₂ : l₂ ⊣ r₂) (φ : l₁' ⟶ l₁) :
    conjugateEquiv (adj₁.comp adj₂) (adj₁'.comp adj₂) (φ ▷ l₂)
      = r₂ ◁ conjugateEquiv adj₁ adj₁' φ := by conjugate

section Assoc
variable {a b c d : B}
variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : b ⟶ c} {r₂ : c ⟶ b} {l₃ : c ⟶ d} {r₃ : d ⟶ c}
variable (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

example : conjugateEquiv (adj₁.comp (adj₂.comp adj₃)) ((adj₁.comp adj₂).comp adj₃)
    (α_ l₁ l₂ l₃).hom = (α_ r₃ r₂ r₁).hom := by conjugate

example : conjugateEquiv ((adj₁.comp adj₂).comp adj₃) (adj₁.comp (adj₂.comp adj₃))
    (α_ l₁ l₂ l₃).inv = (α_ r₃ r₂ r₁).inv := by conjugate

example : conjugateEquiv (Adjunction.comp₃ adj₁ adj₂ adj₃) (adj₁.comp (adj₂.comp adj₃))
    (𝟙 (l₁ ≫ l₂ ≫ l₃)) = (α_ r₃ r₂ r₁).inv := by conjugate

end Assoc

section Unitors
variable {c d : B} {l : c ⟶ d} {r : d ⟶ c} (adj : l ⊣ r)

example : conjugateEquiv adj (adj.comp (Adjunction.id d)) (ρ_ l).hom = (λ_ r).inv := by conjugate

example : conjugateEquiv adj ((Adjunction.id c).comp adj) (λ_ l).hom = (ρ_ r).inv := by conjugate

example : conjugateEquiv (adj.comp (Adjunction.id d)) adj (ρ_ l).inv = (λ_ r).hom := by conjugate

example : conjugateEquiv ((Adjunction.id c).comp adj) adj (λ_ l).inv = (ρ_ r).hom := by conjugate

end Unitors

example {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₂ : l₂ ⊣ r₂)
    {l₃ l₃' : c ⟶ d} {r₃ r₃' : d ⟶ c} (adj₃ : l₃ ⊣ r₃) (adj₃' : l₃' ⊣ r₃') (φ : l₃' ⟶ l₃) :
    conjugateEquiv (adj₁.comp (adj₂.comp adj₃)) (adj₁.comp (adj₂.comp adj₃'))
        (l₁ ◁ (l₂ ◁ φ))
      = (conjugateEquiv adj₃ adj₃' φ ▷ r₂) ▷ r₁ := by conjugate

example {a b c : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ l₂' l₂'' : b ⟶ c} {r₂ r₂' r₂'' : c ⟶ b}
    (adj₂ : l₂ ⊣ r₂) (adj₂' : l₂' ⊣ r₂') (adj₂'' : l₂'' ⊣ r₂'')
    (φ : l₂' ⟶ l₂) (ψ : l₂'' ⟶ l₂') :
    conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂'') (l₁ ◁ ψ ≫ l₁ ◁ φ)
      = conjugateEquiv adj₂ adj₂' φ ▷ r₁ ≫ conjugateEquiv adj₂' adj₂'' ψ ▷ r₁ := by
  conjugate [adj₂']

example {a b c : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ l₂' l₂'' : b ⟶ c} {r₂ r₂' r₂'' : c ⟶ b}
    (adj₂ : l₂ ⊣ r₂) (adj₂' : l₂' ⊣ r₂') (adj₂'' : l₂'' ⊣ r₂'')
    (φ : l₂' ⟶ l₂) (ψ : l₂'' ⟶ l₂') :
    conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂'') (l₁ ◁ ψ ≫ l₁ ◁ φ)
      = conjugateEquiv adj₂ adj₂' φ ▷ r₁ ≫ conjugateEquiv adj₂' adj₂'' ψ ▷ r₁ := by
  conjugate

example {a b c : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₂ : l₂ ⊣ r₂) :
    conjugateEquiv (adj₁.comp adj₂) ((adj₁.comp (Adjunction.id b)).comp adj₂)
        ((ρ_ l₁).hom ▷ l₂) = r₂ ◁ (λ_ r₁).inv := by conjugate

end Generic

section Functor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

example (F : A ⥤ᵖ D) {c d : A} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : l₂ ⟶ l₁) :
    conjugateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) (F.map₂ φ)
      = F.map₂ (conjugateEquiv adj₁ adj₂ φ) := by conjugate

example (F : A ⥤ᵖ D) (a : A) :
    conjugateEquiv (Adjunction.id (F.obj a)) (F.mapAdjunction (Adjunction.id a))
      (F.mapId a).hom = (F.mapId a).inv := by conjugate

example (F : A ⥤ᵖ D) (a : A) :
    conjugateEquiv (F.mapAdjunction (Adjunction.id a)) (Adjunction.id (F.obj a))
      (F.mapId a).inv = (F.mapId a).hom := by conjugate

example (F : A ⥤ᵖ D) {a b c : A} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    (adjf : f ⊣ f') (adjg : g ⊣ g') :
    conjugateEquiv ((F.mapAdjunction adjf).comp (F.mapAdjunction adjg))
        (F.mapAdjunction (adjf.comp adjg)) (F.mapComp f g).hom
      = (F.mapComp g' f').inv := by conjugate

example (F : A ⥤ᵖ D) {a b c : A} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    (adjf : f ⊣ f') (adjg : g ⊣ g') :
    conjugateEquiv (F.mapAdjunction (adjf.comp adjg))
        ((F.mapAdjunction adjf).comp (F.mapAdjunction adjg)) (F.mapComp f g).inv
      = (F.mapComp g' f').hom := by conjugate

end Functor

section Prod

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

example {a₁ b₁ : P} {a₂ b₂ : Q} {f₁ f₁' : a₁ ⟶ b₁} {g₁ g₁' : b₁ ⟶ a₁}
    {f₂ f₂' : a₂ ⟶ b₂} {g₂ g₂' : b₂ ⟶ a₂}
    (adj₁ : f₁ ⊣ g₁) (adj₁' : f₁' ⊣ g₁') (adj₂ : f₂ ⊣ g₂) (adj₂' : f₂' ⊣ g₂')
    (φ : f₁' ⟶ f₁) (ψ : f₂' ⟶ f₂) :
    conjugateEquiv (Adjunction.prodAdj adj₁ adj₂) (Adjunction.prodAdj adj₁' adj₂')
        ((φ, ψ) : ((f₁', f₂') ⟶ (f₁, f₂)))
      = ((conjugateEquiv adj₁ adj₁' φ, conjugateEquiv adj₂ adj₂' ψ) :
          ((g₁, g₂) ⟶ (g₁', g₂'))) := by conjugate

end Prod

section Diagnostic

variable {B : Type u} [Bicategory.{w, v} B] {c d : B} {l : c ⟶ d} {r : d ⟶ c} (adj : l ⊣ r)

example : conjugateEquiv adj adj (𝟙 l) = 𝟙 r := by
  conjugate?
  rfl

example : conjugateEquiv adj adj (𝟙 l) = 𝟙 r := by
  conjugate_nf
  rfl

end Diagnostic

end CategoryTheory.Bicategory.Conjugate.Tests
