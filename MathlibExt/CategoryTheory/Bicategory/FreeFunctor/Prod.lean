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

public import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Tactic
public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Product support for free-functor coherence

This module equips the free pseudofunctor syntax on `C × D` with lift instances that recognize
identity, composition, whiskering, and associators componentwise. These instances let
`functor_coherence` normalize pseudofunctors whose source is a product bicategory without adding
a separate product constructor to the syntax.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory FreeFunctorBicategory

universe w v u

namespace Mathlib.Tactic.FunctorCoherence

open BicatSort

section Prod

variable {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]

/-! ### Objects

Nothing to do: `(x, y) : C × D` is a generator of `Free (of (C × D))` and `liftObjOf` already
gives `LiftObj (x, y) (FObj.of (x, y))`. This is the canonical spelling and every instance below
agrees with it — that is the whole reason the `sectL`/`sectR` route is not viable. -/

/-! ### 1-cells

A pair of 1-cells is an atom unless both slots are simultaneously an identity or simultaneously a
composite. `liftHomOf` (priority 100) supplies the atom case; the two instances here take
precedence on the two structured cases.

These lift instances carry object variables that appear only via `LiftObj` / `LiftHom` indices.
Those indices use `outParam` to drive synthesis, so Lean considers the variables used;
no `unusedArguments` suppression is needed. This is the shared reason across the `Prod`
and `Tactic` families — the same index-driven mechanism, not per-instance busywork.
-/

/-- `(𝟙 x, 𝟙 y)` is `𝟙 (x, y)` on the nose. -/
instance liftHomProdId (x : C) (y : D) (l : Free (of (C × D))) [LiftObj ((x, y) : C × D) l] :
    LiftHom (la := l) (lb := l) ((𝟙 x, 𝟙 y) : ((x, y) : C × D) ⟶ (x, y)) (𝟙 l) := ⟨⟩

/-- `(p ≫ p', q ≫ q')` is `(p, q) ≫ (p', q')` on the nose. As in `liftHomComp`, the object
premise comes first so the middle free object is determined before the two 1-cell premises. -/
instance liftHomProdComp {x₁ x₂ x₃ : C} {y₁ y₂ y₃ : D} {l₁ l₂ l₃ : Free (of (C × D))}
    [LiftObj ((x₂, y₂) : C × D) l₂] (p : x₁ ⟶ x₂) (p' : x₂ ⟶ x₃) (q : y₁ ⟶ y₂) (q' : y₂ ⟶ y₃)
    {m : l₁ ⟶ l₂} {m' : l₂ ⟶ l₃}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    [LiftHom ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m'] :
    LiftHom (la := l₁) (lb := l₃) ((p ≫ p', q ≫ q') : ((x₁, y₁) : C × D) ⟶ (x₃, y₃))
      (m ≫ m') := ⟨⟩

/-! ### 2-cells

One instance per constraint former, each firing only on the balanced pair. The unbalanced
pairs deliberately have no instance; see the header. -/

variable {x₁ x₂ x₃ x₄ : C} {y₁ y₂ y₃ y₄ : D}
variable {l₁ l₂ l₃ l₄ : Free (of (C × D))}

instance liftHom₂ProdId (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ ((𝟙 p, 𝟙 q) : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p, q)) (𝟙 m) := ⟨⟩

instance liftHom₂ProdComp {p p' p'' : x₁ ⟶ x₂} {q q' q'' : y₁ ⟶ y₂} {m m' m'' : l₁ ⟶ l₂}
    [LiftHom ((p', q') : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m']
    (Γ : p ⟶ p') (Γ' : p' ⟶ p'') (Δ : q ⟶ q') (Δ' : q' ⟶ q'')
    {G : m ⟶ m'} {G' : m' ⟶ m''}
    [LiftHom₂ ((Γ, Δ) : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p', q')) G]
    [LiftHom₂ ((Γ', Δ') : ((p', q') : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p'', q'')) G'] :
    LiftHom₂ ((Γ ≫ Γ', Δ ≫ Δ') : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p'', q''))
      (G ≫ G') := ⟨⟩

instance liftHom₂ProdWhiskerLeft (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    {p' p'' : x₂ ⟶ x₃} {q' q'' : y₂ ⟶ y₃} {m' m'' : l₂ ⟶ l₃}
    (Γ : p' ⟶ p'') (Δ : q' ⟶ q'') {G : m' ⟶ m''}
    [LiftHom₂ ((Γ, Δ) : ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) ⟶ (p'', q'')) G] :
    LiftHom₂ ((p ◁ Γ, q ◁ Δ) :
        ((p ≫ p', q ≫ q') : ((x₁, y₁) : C × D) ⟶ (x₃, y₃)) ⟶ (p ≫ p'', q ≫ q''))
      (m ◁ G) := ⟨⟩

instance liftHom₂ProdWhiskerRight {p p' : x₁ ⟶ x₂} {q q' : y₁ ⟶ y₂} {m m' : l₁ ⟶ l₂}
    (Γ : p ⟶ p') (Δ : q ⟶ q') {G : m ⟶ m'}
    [LiftHom₂ ((Γ, Δ) : ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p', q')) G]
    (p'' : x₂ ⟶ x₃) (q'' : y₂ ⟶ y₃) {m'' : l₂ ⟶ l₃}
    [LiftHom ((p'', q'') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m''] :
    LiftHom₂ ((Γ ▷ p'', Δ ▷ q'') :
        ((p ≫ p'', q ≫ q'') : ((x₁, y₁) : C × D) ⟶ (x₃, y₃)) ⟶ (p' ≫ p'', q' ≫ q''))
      (G ▷ m'') := ⟨⟩

instance liftHom₂ProdAssocHom (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) (p' : x₂ ⟶ x₃) (q' : y₂ ⟶ y₃)
    (p'' : x₃ ⟶ x₄) (q'' : y₃ ⟶ y₄) {m : l₁ ⟶ l₂} {m' : l₂ ⟶ l₃} {m'' : l₃ ⟶ l₄}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    [LiftHom ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m']
    [LiftHom ((p'', q'') : ((x₃, y₃) : C × D) ⟶ (x₄, y₄)) m''] :
    LiftHom₂ (((α_ p p' p'').hom, (α_ q q' q'').hom) :
        (((p ≫ p') ≫ p'', (q ≫ q') ≫ q'') : ((x₁, y₁) : C × D) ⟶ (x₄, y₄)) ⟶
          (p ≫ p' ≫ p'', q ≫ q' ≫ q''))
      (α_ m m' m'').hom := ⟨⟩

instance liftHom₂ProdAssocInv (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) (p' : x₂ ⟶ x₃) (q' : y₂ ⟶ y₃)
    (p'' : x₃ ⟶ x₄) (q'' : y₃ ⟶ y₄) {m : l₁ ⟶ l₂} {m' : l₂ ⟶ l₃} {m'' : l₃ ⟶ l₄}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m]
    [LiftHom ((p', q') : ((x₂, y₂) : C × D) ⟶ (x₃, y₃)) m']
    [LiftHom ((p'', q'') : ((x₃, y₃) : C × D) ⟶ (x₄, y₄)) m''] :
    LiftHom₂ (((α_ p p' p'').inv, (α_ q q' q'').inv) :
        ((p ≫ p' ≫ p'', q ≫ q' ≫ q'') : ((x₁, y₁) : C × D) ⟶ (x₄, y₄)) ⟶
          ((p ≫ p') ≫ p'', (q ≫ q') ≫ q''))
      (α_ m m' m'').inv := ⟨⟩

instance liftHom₂ProdLeftUnitorHom (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((λ_ p).hom, (λ_ q).hom) :
        ((𝟙 x₁ ≫ p, 𝟙 y₁ ≫ q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p, q))
      (λ_ m).hom := ⟨⟩

instance liftHom₂ProdLeftUnitorInv (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((λ_ p).inv, (λ_ q).inv) :
        ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (𝟙 x₁ ≫ p, 𝟙 y₁ ≫ q))
      (λ_ m).inv := ⟨⟩

instance liftHom₂ProdRightUnitorHom (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((ρ_ p).hom, (ρ_ q).hom) :
        ((p ≫ 𝟙 x₂, q ≫ 𝟙 y₂) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p, q))
      (ρ_ m).hom := ⟨⟩

instance liftHom₂ProdRightUnitorInv (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂) {m : l₁ ⟶ l₂}
    [LiftHom ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) m] :
    LiftHom₂ (((ρ_ p).inv, (ρ_ q).inv) :
        ((p, q) : ((x₁, y₁) : C × D) ⟶ (x₂, y₂)) ⟶ (p ≫ 𝟙 x₂, q ≫ 𝟙 y₂))
      (ρ_ m).inv := ⟨⟩

end Prod

end Mathlib.Tactic.FunctorCoherence

end CategoryTheory
