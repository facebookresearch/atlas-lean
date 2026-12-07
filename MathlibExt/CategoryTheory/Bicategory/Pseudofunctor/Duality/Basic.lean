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

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Product
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso

/-!
# Shared helpers for `Co` / `Coop` pseudofunctor duals

This file provides compatibility wrappers and left-bracketed 2-cell equations
shared by the `Co` and `Coop` pseudofunctor duals. The canonical iso-level
right-hand sides `assocRHS`, `leftUnitorRHS`, `rightUnitorRHS` live in
`Pseudofunctor.Map2Iso`; here `coAssocRHS`, `coLUnitRHS`, `coRUnitRHS` are
aliases preserving the dual-specific names. The iso-level identifications
`map₂Iso_assoc`, `map₂Iso_lUnit`, `map₂Iso_rUnit` are compatibility wrappers
around the canonical `map₂Iso_associator`, `map₂Iso_leftUnitor`,
`map₂Iso_rightUnitor`. Left-bracketed inverse lemmas are derived from the
canonical inverse projections `map₂_associator_inv`, `map₂_leftUnitor_inv`,
`map₂_rightUnitor_inv`; genuinely dual-specific left-bracketed statements
`assoc_hom_lb`, `wl_lb`, `wr_lb` are retained.

## Main definitions

* `Pseudofunctor.Dual.coAssocRHS`, `coLUnitRHS`, `coRUnitRHS`: aliases of the
  canonical RHS isos from `Map2Iso`.
* `Pseudofunctor.Dual.map₂Iso_assoc`, `map₂Iso_lUnit`, `map₂Iso_rUnit`:
  compatibility wrappers identifying `F.map₂Iso` of associator / unitor 2-cells
  with the canonical RHS isos.
* `Pseudofunctor.Dual.assoc_inv_lb`, `assoc_hom_lb`, `lUnit_inv_lb`, `rUnit_inv_lb`,
  `wl_lb`, `wr_lb`: left-bracketed forms of `F.map₂` applied to associator, unitor, and
  whiskering 2-cells, with inverse forms derived from canonical inverse projections.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor

namespace Dual

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- RHS of the associator law as an iso, named `coAssocRHS` to avoid collision
with `Pseudofunctor.assocRHS` defined in `Map2Iso`. This is an alias of the
canonical `assocRHS`. -/
abbrev coAssocRHS (F : A ⥤ᵖ D) {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map ((f ≫ g) ≫ h) ≅ F.map (f ≫ g ≫ h) :=
  F.assocRHS f g h

/-- Compatibility wrapper for `map₂Iso_associator` preserving the `Dual` public name. -/
lemma map₂Iso_assoc (F : A ⥤ᵖ D) {a b c d : A} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : F.map₂Iso (α_ f g h) = coAssocRHS F f g h := by
  simp only [coAssocRHS]
  exact F.map₂Iso_associator f g h

/-- RHS of the left-unitor law as an iso, alias of `leftUnitorRHS`. -/
abbrev coLUnitRHS (F : A ⥤ᵖ D) {a b : A} (f : a ⟶ b) : F.map (𝟙 a ≫ f) ≅ F.map f :=
  F.leftUnitorRHS f

/-- Compatibility wrapper for `map₂Iso_leftUnitor`. -/
lemma map₂Iso_lUnit (F : A ⥤ᵖ D) {a b : A} (f : a ⟶ b) :
    F.map₂Iso (λ_ f) = coLUnitRHS F f := by
  simp only [coLUnitRHS]
  exact F.map₂Iso_leftUnitor f

/-- RHS of the right-unitor law as an iso, alias of `rightUnitorRHS`. -/
abbrev coRUnitRHS (F : A ⥤ᵖ D) {a b : A} (f : a ⟶ b) : F.map (f ≫ 𝟙 b) ≅ F.map f :=
  F.rightUnitorRHS f

/-- Compatibility wrapper for `map₂Iso_rightUnitor`. -/
lemma map₂Iso_rUnit (F : A ⥤ᵖ D) {a b : A} (f : a ⟶ b) :
    F.map₂Iso (ρ_ f) = coRUnitRHS F f := by
  simp only [coRUnitRHS]
  exact F.map₂Iso_rightUnitor f

/-- `map₂ (α).inv`, left-bracketed: shape presented by `Co`.
Derived from the canonical `map₂Iso_associator`. -/
theorem assoc_inv_lb (F : A ⥤ᵖ D) {a b c d : A} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv =
      ((((F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom) ≫
        (α_ (F.map f) (F.map g) (F.map h)).inv) ≫
        (F.mapComp f g).inv ▷ F.map h) ≫ (F.mapComp (f ≫ g) h).inv := by
  have h' := congrArg Iso.inv (F.map₂Iso_associator f g h)
  simp only [Category.assoc] at h' ⊢
  simpa using h'

/-- `map₂ (α).hom`, left-bracketed: shape presented by `Coop`.
Genuinely dual-specific left-bracketed statement, but its proof is the canonical
`map₂_associator`. -/
theorem assoc_hom_lb (F : A ⥤ᵖ D) {a b c d : A} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    F.map₂ (α_ f g h).hom =
      ((((F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h) ≫
        (α_ (F.map f) (F.map g) (F.map h)).hom) ≫
        F.map f ◁ (F.mapComp g h).inv) ≫ (F.mapComp f (g ≫ h)).inv := by
  simp only [Category.assoc]
  exact F.map₂_associator f g h

/-- `map₂ (λ).inv`, left-bracketed. Derived from canonical `map₂Iso_leftUnitor`. -/
theorem lUnit_inv_lb (F : A ⥤ᵖ D) {a b : A} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv =
      ((λ_ (F.map f)).inv ≫ (F.mapId a).inv ▷ F.map f) ≫ (F.mapComp (𝟙 a) f).inv := by
  have h' := congrArg Iso.inv (F.map₂Iso_leftUnitor f)
  simp only [Category.assoc] at h' ⊢
  simpa using h'

/-- `map₂ (ρ).inv`, left-bracketed. Derived from canonical `map₂Iso_rightUnitor`. -/
theorem rUnit_inv_lb (F : A ⥤ᵖ D) {a b : A} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv =
      ((ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv) ≫ (F.mapComp f (𝟙 b)).inv := by
  have h' := congrArg Iso.inv (F.map₂Iso_rightUnitor f)
  simp only [Category.assoc] at h' ⊢
  simpa using h'

/-- `map₂_whisker_left`, left-bracketed. -/
theorem wl_lb (F : A ⥤ᵖ D) {a b c : A} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    F.map₂ (f ◁ η) = ((F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η) ≫ (F.mapComp f h).inv := by
  rw [Category.assoc]
  exact F.map₂_whisker_left f η

/-- `map₂_whisker_right`, left-bracketed. -/
theorem wr_lb (F : A ⥤ᵖ D) {a b c : A} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    F.map₂ (η ▷ h) = ((F.mapComp f h).hom ≫ F.map₂ η ▷ F.map h) ≫ (F.mapComp g h).inv := by
  rw [Category.assoc]
  exact F.map₂_whisker_right η h

end Dual

end Pseudofunctor

end CategoryTheory
