/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Prod

/-!
# Resolution checks for the product lift instances

The module under test contributes no theorems: it supplies the `LiftHom` and `LiftHom₂`
instances that let the free-functor coherence syntax read a pair of cells in `C × D`
componentwise. The checks below are therefore synthesis checks — each asks Lean to find
the lift for one structured pair, so a missing or mis-indexed instance fails here:
paired identities and composites of 1-cells, and paired identities, composites,
whiskerings, associators and unitors of 2-cells.
-/

namespace CategoryTheory

open Bicategory FreeFunctorBicategory

universe w v u

namespace Mathlib.Tactic.FunctorCoherence

open BicatSort

variable {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]

/-- The paired identity 1-cell lifts to the identity of the free object. -/
example (x : C) (y : D) (l : Free (of (C × D))) [LiftObj ((x, y) : C × D) l] :
    LiftHom (la := l) (lb := l) ((𝟙 x, 𝟙 y) : ((x, y) : C × D) ⟶ (x, y)) (𝟙 l) :=
  inferInstance

/-- A pair of composites lifts to the composite of the paired lifts. -/
example {x₁ x₂ x₃ : C} {y₁ y₂ y₃ : D} {l₁ l₂ l₃ : Free (of (C × D))}
    [LiftObj ((x₂, y₂) : C × D) l₂] (p : x₁ ⟶ x₂) (p' : x₂ ⟶ x₃) (q : y₁ ⟶ y₂) (q' : y₂ ⟶ y₃)
    {m : l₁ ⟶ l₂} {m' : l₂ ⟶ l₃}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    [LiftHom ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m'] :
    LiftHom (la := l₁) (lb := l₃) ((p ≫ p', q ≫ q') : ((x₁, y₁) : C × D) ⟶ (x₃, y₃)) (m ≫ m') :=
  inferInstance

variable {x₁ x₂ x₃ x₄ : C} {y₁ y₂ y₃ y₄ : D}
variable {l₁ l₂ l₃ l₄ : Free (of (C × D))}

/-- The paired identity 2-cell lifts to the identity 2-cell. -/
example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ ((𝟙 p, 𝟙 q) : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p, q)) (𝟙 m) :=
  inferInstance

/-- Paired vertical composition lifts to vertical composition. -/
example {p p' p'' : x₁ ⟶ x₂} {q q' q'' : y₁ ⟶ y₂} {m m' m'' : l₁ ⟶ l₂}
    [LiftHom ((p', q') : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m']
    (Γ : p ⟶ p') (Γ' : p' ⟶ p'') (Δ : q ⟶ q') (Δ' : q' ⟶ q'')
    {G : m ⟶ m'} {G' : m' ⟶ m''}
    [LiftHom₂ ((Γ, Δ) : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p', q')) G]
    [LiftHom₂ ((Γ', Δ') : ((p', q') : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p'', q'')) G'] :
    LiftHom₂ ((Γ ≫ Γ', Δ ≫ Δ') : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p'', q''))
      (G ≫ G') :=
  inferInstance

/-- Paired left whiskering lifts to left whiskering. -/
example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    {p' p'' : x₂ ⟶ x₃} {q' q'' : y₂ ⟶ y₃} {m' m'' : l₂ ⟶ l₃}
    (Γ : p' ⟶ p'') (Δ : q' ⟶ q'') {G : m' ⟶ m''}
    [LiftHom₂ ((Γ, Δ) : ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) ⟶ (p'', q'')) G] :
    LiftHom₂ ((p ◁ Γ, q ◁ Δ) :
        ((p ≫ p', q ≫ q') : ((x₁, y₁) : C × D) ⟶ (x₃, y₃)) ⟶ (p ≫ p'', q ≫ q''))
      (m ◁ G) :=
  inferInstance

/-- Paired right whiskering lifts to right whiskering. -/
example {p p' : x₁ ⟶ x₂} {q q' : y₁ ⟶ y₂} {m m' : l₁ ⟶ l₂}
    (Γ : p ⟶ p') (Δ : q ⟶ q') {G : m ⟶ m'}
    [LiftHom₂ ((Γ, Δ) : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p', q')) G]
    (p'' : x₂ ⟶ x₃) (q'' : y₂ ⟶ y₃) {m'' : l₂ ⟶ l₃}
    [LiftHom ((p'', q'') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m''] :
    LiftHom₂ ((Γ ▷ p'', Δ ▷ q'') :
        ((p ≫ p'', q ≫ q'') : ((x₁, y₁) : C × D) ⟶ (x₃, y₃)) ⟶ (p' ≫ p'', q' ≫ q''))
      (G ▷ m'') :=
  inferInstance

/-- The paired associator lifts to the associator, in both directions. -/
example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) (p' : x₂ ⟶ x₃) (q' : y₂ ⟶ y₃)
    (p'' : x₃ ⟶ x₄) (q'' : y₃ ⟶ y₄) {m : l₁ ⟶ l₂} {m' : l₂ ⟶ l₃} {m'' : l₃ ⟶ l₄}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    [LiftHom ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m']
    [LiftHom ((p'', q'') : ((x₃, y₃) : C × D) ⟶ (x₄, y₄)) m''] :
    LiftHom₂ (((α_ p p' p'').hom, (α_ q q' q'').hom) :
        (((p ≫ p') ≫ p'', (q ≫ q') ≫ q'') : ((x₁, y₁) : C × D) ⟶ (x₄, y₄)) ⟶
          (p ≫ p' ≫ p'', q ≫ q' ≫ q''))
      (α_ m m' m'').hom :=
  inferInstance

example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) (p' : x₂ ⟶ x₃) (q' : y₂ ⟶ y₃)
    (p'' : x₃ ⟶ x₄) (q'' : y₃ ⟶ y₄) {m : l₁ ⟶ l₂} {m' : l₂ ⟶ l₃} {m'' : l₃ ⟶ l₄}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    [LiftHom ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m']
    [LiftHom ((p'', q'') : ((x₃, y₃) : C × D) ⟶ (x₄, y₄)) m''] :
    LiftHom₂ (((α_ p p' p'').inv, (α_ q q' q'').inv) :
        ((p ≫ p' ≫ p'', q ≫ q' ≫ q'') : ((x₁, y₁) : C × D) ⟶ (x₄, y₄)) ⟶
          ((p ≫ p') ≫ p'', (q ≫ q') ≫ q''))
      (α_ m m' m'').inv :=
  inferInstance

/-- The paired unitors lift to the unitors, in both directions. -/
example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((λ_ p).hom, (λ_ q).hom) :
        ((𝟙 x₁ ≫ p, 𝟙 y₁ ≫ q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p, q))
      (λ_ m).hom :=
  inferInstance

example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((λ_ p).inv, (λ_ q).inv) :
        ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (𝟙 x₁ ≫ p, 𝟙 y₁ ≫ q))
      (λ_ m).inv :=
  inferInstance

example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((ρ_ p).hom, (ρ_ q).hom) :
        ((p ≫ 𝟙 x₂, q ≫ 𝟙 y₂) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p, q))
      (ρ_ m).hom :=
  inferInstance

example (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((ρ_ p).inv, (ρ_ q).inv) :
        ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p ≫ 𝟙 x₂, q ≫ 𝟙 y₂))
      (ρ_ m).inv :=
  inferInstance

end Mathlib.Tactic.FunctorCoherence

end CategoryTheory
