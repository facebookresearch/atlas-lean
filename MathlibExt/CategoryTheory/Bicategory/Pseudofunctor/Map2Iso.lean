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

/-!
# Iso-level pseudofunctor constraint laws

Mathlib states each pseudofunctor constraint law for the `.hom` direction only.
This module states each law once as an equation of isomorphisms. Both the
`.hom` and `.inv` directions are then immediate projections via `congrArg`.

This supplies both `.hom` and `.inv` forms from a single iso-level statement,
avoiding duplicated proofs and providing the `.inv` companions used when
rewriting.

## Main definitions

* `assocRHS`, `leftUnitorRHS`, `rightUnitorRHS` — the right-hand sides of the
  three constraint laws, as isos.
* `assocRHS`, `leftUnitorRHS`, `rightUnitorRHS` — the right-hand sides of the
  three constraint laws, as isos.
* `map₂Iso_associator`, `map₂Iso_leftUnitor`, `map₂Iso_rightUnitor` — the
  iso-level laws packaging the Mathlib `map₂_*unitor` / `map₂_associator` equations as
  `F.map₂Iso _ = RHS`.
* `map₂_associator_inv`, `map₂_leftUnitor_inv`, `map₂_rightUnitor_inv` —
  the `.inv` directions obtained by projection from the iso-level statements.
  The `.hom` direction is already supplied by Mathlib (`F.map₂_associator`,
  `F.map₂_left_unitor`, `F.map₂_right_unitor`), so no duplicative `*_hom` wrappers are kept.
* `map₂_comp_three`, `map₂_comp_three_assoc` — arity-three forms of
  `map₂_comp`.
* `map₂Iso_inv_map₂_map₂Iso_hom` — conjugation of a 2-cell by two isos
  commutes with `map₂`.

## Implementation notes

Each iso-level lemma is the iso extension of the corresponding Mathlib lemma;
the `.inv` corollary is a `congrArg Iso.inv` projection. Only the
`inv ∘ map₂ ∘ hom` conjugation orientation is provided; the other three are
derivable by symmetry.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-! ## The associator -/

/-- The right-hand side of the associator law, as an iso. -/
abbrev assocRHS (F : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map ((f ≫ g) ≫ h) ≅ F.map (f ≫ g ≫ h) :=
  F.mapComp (f ≫ g) h ≪≫ whiskerRightIso (F.mapComp f g) (F.map h) ≪≫
    α_ (F.map f) (F.map g) (F.map h) ≪≫
    whiskerLeftIso (F.map f) (F.mapComp g h).symm ≪≫ (F.mapComp f (g ≫ h)).symm

/-- **Iso-level** form of `map₂_associator`. -/
lemma map₂Iso_associator (F : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : F.map₂Iso (α_ f g h) = F.assocRHS f g h := by
  ext
  exact F.map₂_associator f g h

/-- The `.inv` direction from the iso-level law.
Mathlib provides `.hom` as `F.map₂_associator`; this is the complementary `inv`. -/
lemma map₂_associator_inv (F : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : F.map₂ (α_ f g h).inv = (F.assocRHS f g h).inv :=
  congrArg Iso.inv (F.map₂Iso_associator f g h)

/-! ## The left unitor -/

/-- The right-hand side of the left-unitor law, as an iso. -/
abbrev leftUnitorRHS (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map (𝟙 a ≫ f) ≅ F.map f :=
  F.mapComp (𝟙 a) f ≪≫ whiskerRightIso (F.mapId a) (F.map f) ≪≫ λ_ (F.map f)

/-- **Iso-level** form of `map₂_left_unitor`. -/
lemma map₂Iso_leftUnitor (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map₂Iso (λ_ f) = F.leftUnitorRHS f := by
  ext
  exact F.map₂_left_unitor f

/-- The `.inv` direction obtained from the iso-level law.
Mathlib provides `F.map₂_left_unitor` for the `.hom` direction. -/
lemma map₂_leftUnitor_inv (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv = (F.leftUnitorRHS f).inv :=
  congrArg Iso.inv (F.map₂Iso_leftUnitor f)

/-! ## The right unitor -/

/-- The right-hand side of the right-unitor law, as an iso. -/
abbrev rightUnitorRHS (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map (f ≫ 𝟙 b) ≅ F.map f :=
  F.mapComp f (𝟙 b) ≪≫ whiskerLeftIso (F.map f) (F.mapId b) ≪≫ ρ_ (F.map f)

/-- **Iso-level** form of `map₂_right_unitor`. -/
lemma map₂Iso_rightUnitor (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map₂Iso (ρ_ f) = F.rightUnitorRHS f := by
  ext
  exact F.map₂_right_unitor f

/-- The `.inv` direction obtained from the iso-level law.
Mathlib provides `F.map₂_right_unitor` for the `.hom` direction. -/
lemma map₂_rightUnitor_inv (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv = (F.rightUnitorRHS f).inv :=
  congrArg Iso.inv (F.map₂Iso_rightUnitor f)

/-! ## Functoriality of `map₂` and conjugation -/

/-- A pseudofunctor maps a right-associated composite of three 2-cells to the
composite of their images. Useful after pasting normalizers expose a
constraint/generator/constraint block. -/
lemma map₂_comp_three (F : B ⥤ᵖ C) {a b : B} {f g h k : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ h) (γ : h ⟶ k) :
    F.map₂ α ≫ F.map₂ β ≫ F.map₂ γ = F.map₂ (α ≫ β ≫ γ) := by
  rw [← F.map₂_comp, ← F.map₂_comp]

/-- Left-associated presentation of `map₂_comp_three`. -/
lemma map₂_comp_three_assoc (F : B ⥤ᵖ C) {a b : B} {f g h k : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ h) (γ : h ⟶ k) :
    (F.map₂ α ≫ F.map₂ β) ≫ F.map₂ γ = F.map₂ ((α ≫ β) ≫ γ) := by
  rw [← F.map₂_comp, ← F.map₂_comp]

/-- Mapping a cell conjugated by two isomorphisms is the conjugate of its image.
Stating the three-factor pattern directly lets normalizers fuse a
`map₂Iso.inv`/`map₂`/`map₂Iso.hom` sandwich in one rewrite, rather than
searching the ambient dependent pasting twice with `map₂_comp` in reverse.

Only the `inv`-`hom` orientation is provided; the other three are symmetric
and derivable on demand. -/
lemma map₂Iso_inv_map₂_map₂Iso_hom (F : B ⥤ᵖ C) {a b : B} {f g f' g' : a ⟶ b}
    (i : f ≅ g) (j : f' ≅ g') (α : f ⟶ f') :
    (F.map₂Iso i).inv ≫ F.map₂ α ≫ (F.map₂Iso j).hom =
      F.map₂ (i.inv ≫ α ≫ j.hom) := by
  change F.map₂ i.inv ≫ F.map₂ α ≫ F.map₂ j.hom = _
  rw [← F.map₂_comp, ← F.map₂_comp]

end CategoryTheory.Pseudofunctor
