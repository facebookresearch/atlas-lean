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

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
public import MathlibExt.CategoryTheory.Bicategory.Conjugate.Attr
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.MateTransport.Conjugate
public import MathlibExt.CategoryTheory.Bicategory.Normalize.Prove

public meta section


/-!
# Conjugate rule base

The rule base for the `conjugate` normalizer.  It contains step combinators used
to build proof terms without rewriting, the flip lemmas translating between `hom`
and `inv` statements, the missing associator and unitor atoms, and the
pseudofunctor and product rules.

Mathlib already proves conjugation is a contravariant homomorphism via
`conjugateEquiv_comp`, `conjugateEquiv_whiskerLeft`, `conjugateEquiv_whiskerRight`,
`conjugateEquiv_associator_hom` and `conjugateEquiv_id`.  This file supplies the
remaining atoms needed for systematic normalization.

This module is the canonical home for generic bicategorical conjugation facts
used by tricategory duality:

* `Pseudofunctor.conjugate_map₂` and `Pseudofunctor.conjugate_mapId`
* `Bicategory.conjugateEquiv_prod`
* `Bicategory.Adjunction.prod_comp`
* `Bicategory.conjugateEquiv_ofIsoLeft` (and right variant `conjugateEquiv_ofIsoLeft_right`)

These bicategorical identities also apply to the adjunctions in tricategory comparisons.

The `mapUnit_comp` proof depends on the full normalizer `Normalize.Prove` via
`bicat_normalize`: after unfolding `compUnit` and `mapAdjunction` the goal
contains several `⊗≫` insertions and `map₂` distribution across whiskerings,
which `bicat_normalize` handles via staged `push_map2` + `functor_coherence` +
`bicategory`.
-/

namespace CategoryTheory.Pseudofunctor

open CategoryTheory Category Bicategory Bicategory.Adjunction

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- `mapAdjunction` respects composition on the unit side.
The unit of the mapped composite equals the unit of the composite of mapped
adjunctions, up to the two compositors.  No adjunction axioms are used;
this is pure pseudofunctor coherence.

This proof uses `bicat_normalize` and therefore this file still imports
`Normalize.Prove`.  See module doc for why the dependency is retained. -/
theorem mapUnit_comp (F : B ⥤ᵖ C) {a b c : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} (adjf : f ⊣ f') (adjg : g ⊣ g') :
    (F.mapAdjunction (adjf.comp adjg)).unit ≫
        (F.mapComp f g).hom ▷ F.map (g' ≫ f') ≫
        (F.map f ≫ F.map g) ◁ (F.mapComp g' f').hom
      = ((F.mapAdjunction adjf).comp (F.mapAdjunction adjg)).unit := by
  simp only [Adjunction.comp, Adjunction.compUnit, mapAdjunction]
  bicat_normalize [map₂_associator_inv, assocRHS, map₂_leftUnitor_inv, map₂_rightUnitor_inv]

/-- Gurski A.2.7: conjugation commutes with the pseudofunctor compositor,
up to inverse. The compositor is sent to its inverse under conjugation
between the two ways of mapping a composite adjunction. -/
theorem conjugate_mapComp (F : B ⥤ᵖ C) {a b c : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} (adjf : f ⊣ f') (adjg : g ⊣ g') :
    conjugateEquiv ((F.mapAdjunction adjf).comp (F.mapAdjunction adjg))
        (F.mapAdjunction (adjf.comp adjg)) (F.mapComp f g).hom
      = (F.mapComp g' f').inv := by
  have ht := (F.mapAdjunction (adjf.comp adjg)).left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerRight_iso,
    whiskerRightIso_hom, Iso.trans_hom, Iso.refl_hom, id_whiskerRight,
    Category.comp_id] at ht
  rw [← Equiv.eq_symm_apply, conjugateEquiv_symm_apply', ← mapUnit_comp F adjf adjg]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
  iterate 3
    try simp only [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality, reassoc_of% ht]
  simp

/-- Conjugation commutes with `map₂`. Canonical bicategory-layer version. -/
@[conjugate]
theorem conjugate_map₂ {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {c d : A} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (F : A ⥤ᵖ D) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : l₂ ⟶ l₁) :
    conjugateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) (F.map₂ φ)
      = F.map₂ (conjugateEquiv adj₁ adj₂ φ) := by
  simp only [conjugateEquiv_apply', mapAdjunction,
    PrelaxFunctor.map₂_comp, map₂_whisker_left, map₂_whisker_right,
    map₂_associator_inv, map₂_rightUnitor_inv, map₂_left_unitor,
    rightUnitorRHS, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    whiskerLeft_id, Category.id_comp]

/-- Inverse conjugation commutes with `map₂` through the same two complete
mapped adjunctions as `conjugate_map₂`. -/
theorem conjugate_map₂_symm {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {c d : A} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (F : A ⥤ᵖ D) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : r₁ ⟶ r₂) :
    (conjugateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)).symm (F.map₂ φ)
      = F.map₂ ((conjugateEquiv adj₁ adj₂).symm φ) := by
  exact mapConjugateEquiv_symm F adj₁ adj₂ φ

/-- Both maps of a conjugate Iso are preserved by the actual mapped
adjunctions, including their weak `mapId` and `mapComp` constraints. -/
theorem conjugate_map₂Iso {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {c d : A} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (F : A ⥤ᵖ D) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : l₂ ≅ l₁) :
    conjugateIsoEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) (F.map₂Iso φ)
      = F.map₂Iso (conjugateIsoEquiv adj₁ adj₂ φ) := by
  exact mapConjugateIsoEquiv F adj₁ adj₂ φ

/-- The complete inverse-conjugate Iso is preserved through the same
original mapped adjunction cap records. -/
theorem conjugate_map₂Iso_symm {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {c d : A} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (F : A ⥤ᵖ D) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : r₁ ≅ r₂) :
    (conjugateIsoEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)).symm (F.map₂Iso φ)
      = F.map₂Iso ((conjugateIsoEquiv adj₁ adj₂).symm φ) := by
  exact mapConjugateIsoEquiv_symm F adj₁ adj₂ φ

/-- Conjugation carries `mapId` to its inverse. Canonical bicategory-layer version. -/
@[conjugate]
theorem conjugate_mapId {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] (F : A ⥤ᵖ D) (a : A) :
    conjugateEquiv (Bicategory.Adjunction.id (F.obj a))
        (F.mapAdjunction (Bicategory.Adjunction.id a)) (F.mapId a).hom
      = (F.mapId a).inv := by
  simp only [conjugateEquiv_apply', mapAdjunction,
    Bicategory.Adjunction.id,
    map₂_rightUnitor_inv,
    rightUnitorRHS, Iso.trans_inv,
    whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc]
  iterate 6
    try simp only [← Bicategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id_assoc]
  simp only [whisker_exchange]
  bicategory
  simp [unitors_equal]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

open CategoryTheory Category Bicategory Pseudofunctor Bicategory.Adjunction

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u} [Bicategory.{w, v} B]

/-- Conjugation in a product bicategory is componentwise. Canonical version. -/
@[conjugate]
theorem conjugateEquiv_prod {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₁}
    [Bicategory.{w₁, v₁} Q] {a₁ b₁ : P} {a₂ b₂ : Q}
    {f₁ f₁' : a₁ ⟶ b₁} {g₁ g₁' : b₁ ⟶ a₁}
    {f₂ f₂' : a₂ ⟶ b₂} {g₂ g₂' : b₂ ⟶ a₂}
    (adj₁ : f₁ ⊣ g₁) (adj₁' : f₁' ⊣ g₁') (adj₂ : f₂ ⊣ g₂) (adj₂' : f₂' ⊣ g₂')
    (φ : f₁' ⟶ f₁) (ψ : f₂' ⟶ f₂) :
    conjugateEquiv (Bicategory.Adjunction.prodAdj adj₁ adj₂)
        (Bicategory.Adjunction.prodAdj adj₁' adj₂')
        ((φ, ψ) : ((f₁', f₂') ⟶ (f₁, f₂)))
      = ((conjugateEquiv adj₁ adj₁' φ, conjugateEquiv adj₂ adj₂' ψ) :
          ((g₁, g₂) ⟶ (g₁', g₂'))) := by
  refine Prod.ext ?_ ?_
  · simp only [conjugateEquiv_apply', Bicategory.Adjunction.prodAdj]
    rfl
  · simp only [conjugateEquiv_apply', Bicategory.Adjunction.prodAdj]
    rfl

variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

variable {l₁' : c ⟶ d} {l₂' : c ⟶ d}

/-- Conjugation across an `ofIsoLeft` re-presentation of the source adjunction. -/
theorem conjugateEquiv_ofIsoLeft {l₁' : c ⟶ d} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (e : l₁ ≅ l₁') (φ : l₂ ⟶ l₁') :
    conjugateEquiv (adj₁.ofIsoLeft e) adj₂ φ = conjugateEquiv adj₁ adj₂ (φ ≫ e.inv) := by
  simp only [conjugateEquiv_apply', Adjunction.ofIsoLeft, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  simp only [associator_inv_naturality_middle_assoc]

/-- Conjugation across an `ofIsoLeft` re-presentation of the target adjunction. -/
theorem conjugateEquiv_ofIsoLeft_right (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₂ ≅ l₂')
    (φ : l₂' ⟶ l₁) :
    conjugateEquiv adj₁ (adj₂.ofIsoLeft e) φ = conjugateEquiv adj₁ adj₂ (e.hom ≫ φ) := by
  simp only [conjugateEquiv_apply', Adjunction.ofIsoLeft, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.Adjunction

open CategoryTheory Category Bicategory

universe w₁ v₁ u₁

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₁} [Bicategory.{w₁, v₁} Q]
variable {a₁ b₁ c₁ : P} {a₂ b₂ c₂ : Q}
variable {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ a₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ a₂}
variable {h₁ : b₁ ⟶ c₁} {k₁ : c₁ ⟶ b₁} {h₂ : b₂ ⟶ c₂} {k₂ : c₂ ⟶ b₂}

/-- `Adjunction.prod` is monoidal for composition. -/
theorem prod_comp (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (adj₃ : h₁ ⊣ k₁) (adj₄ : h₂ ⊣ k₂) :
    (Bicategory.Adjunction.prodAdj adj₁ adj₂).comp
        (Bicategory.Adjunction.prodAdj adj₃ adj₄)
      = Bicategory.Adjunction.prodAdj (adj₁.comp adj₃) (adj₂.comp adj₄) := rfl

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory.Conjugate

open CategoryTheory Category Bicategory Pseudofunctor Bicategory.Adjunction

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

section Steps

variable {B : Type u} [Bicategory.{w, v} B] {c d : B}
variable {l₁ l₂ l₃ l₁' l₂' : c ⟶ d} {r₁ r₂ r₃ : d ⟶ c}

/-- Split a composite into two already-proved conjugations. -/
theorem step_comp (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)
    (α : l₂ ⟶ l₁) (β : l₃ ⟶ l₂) {A : r₁ ⟶ r₂} {C : r₂ ⟶ r₃}
    (hA : conjugateEquiv adj₁ adj₂ α = A) (hC : conjugateEquiv adj₂ adj₃ β = C) :
    conjugateEquiv adj₁ adj₃ (β ≫ α) = A ≫ C := by
  rw [← conjugateEquiv_comp adj₁ adj₂ adj₃, hA, hC]

/-- Rewrite the argument of a conjugation before applying a rule. -/
theorem step_arg (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) {φ φ' : l₂ ⟶ l₁} (h : φ = φ')
    {A : r₁ ⟶ r₂} (hA : conjugateEquiv adj₁ adj₂ φ' = A) :
    conjugateEquiv adj₁ adj₂ φ = A := by subst h; exact hA

/-- Conjugation across `ofIsoLeft` on the source.
Compatibility wrapper for `Bicategory.conjugateEquiv_ofIsoLeft`. -/
theorem ofIsoLeft_src (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₁ ≅ l₁')
    (φ : l₂ ⟶ l₁') :
    conjugateEquiv (adj₁.ofIsoLeft e) adj₂ φ =
      conjugateEquiv adj₁ adj₂ (φ ≫ e.inv) :=
  Bicategory.conjugateEquiv_ofIsoLeft adj₁ adj₂ e φ

/-- Conjugation across `ofIsoLeft` on the target.
Compatibility wrapper for `conjugateEquiv_ofIsoLeft_right`. -/
theorem ofIsoLeft_tgt (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₂ ≅ l₂')
    (φ : l₂' ⟶ l₁) :
    conjugateEquiv adj₁ (adj₂.ofIsoLeft e) φ =
      conjugateEquiv adj₁ adj₂ (e.hom ≫ φ) :=
  Bicategory.conjugateEquiv_ofIsoLeft_right adj₁ adj₂ e φ

/-- Peel `ofIsoLeft` from source, reducing to smaller problem. -/
theorem step_ofIsoLeft_src (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₁ ≅ l₁') (φ : l₂ ⟶ l₁')
    {A : r₁ ⟶ r₂} (h : conjugateEquiv adj₁ adj₂ (φ ≫ e.inv) = A) :
    conjugateEquiv (adj₁.ofIsoLeft e) adj₂ φ = A :=
  (ofIsoLeft_src adj₁ adj₂ e φ).trans h

/-- Peel `ofIsoLeft` from target. -/
theorem step_ofIsoLeft_tgt (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₂ ≅ l₂') (φ : l₂' ⟶ l₁)
    {A : r₁ ⟶ r₂} (h : conjugateEquiv adj₁ adj₂ (e.hom ≫ φ) = A) :
    conjugateEquiv adj₁ (adj₂.ofIsoLeft e) φ = A :=
  (ofIsoLeft_tgt adj₁ adj₂ e φ).trans h

end Steps

section Flip

variable {B : Type u} [Bicategory.{w, v} B] {c d : B}
variable {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

/-- Flip a `hom` conjugation equation to the corresponding `inv` equation. -/
theorem inv_of (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (X : l₂ ≅ l₁) (Y : r₁ ≅ r₂)
    (hh : conjugateEquiv adj₁ adj₂ X.hom = Y.hom) :
    conjugateEquiv adj₂ adj₁ X.inv = Y.inv :=
  congrArg Iso.inv (Iso.ext hh : conjugateIsoEquiv adj₁ adj₂ X = Y)

/-- Flip with inverse on right hand side. -/
theorem inv_of' (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (X : l₂ ≅ l₁) (Y : r₂ ≅ r₁)
    (hh : conjugateEquiv adj₁ adj₂ X.hom = Y.inv) :
    conjugateEquiv adj₂ adj₁ X.inv = Y.hom :=
  inv_of adj₁ adj₂ X Y.symm hh

/-- Reverse flip from `inv` to `hom`. -/
theorem hom_of (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (X : l₁ ≅ l₂) (Y : r₁ ≅ r₂)
    (hh : conjugateEquiv adj₁ adj₂ X.inv = Y.hom) :
    conjugateEquiv adj₂ adj₁ X.hom = Y.inv :=
  inv_of adj₁ adj₂ X.symm Y hh

/-- Reverse flip with inverse on right. -/
theorem hom_of' (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (X : l₁ ≅ l₂) (Y : r₂ ≅ r₁)
    (hh : conjugateEquiv adj₁ adj₂ X.inv = Y.inv) :
    conjugateEquiv adj₂ adj₁ X.hom = Y.hom :=
  inv_of adj₁ adj₂ X.symm Y.symm hh

end Flip

attribute [conjugate]
  conjugateEquiv_id
  conjugateEquiv_whiskerLeft
  conjugateEquiv_whiskerRight
  conjugateEquiv_associator_hom
  Pseudofunctor.conjugate_mapComp

attribute [conjugate_adj] Pseudofunctor.mapAdjunction CategoryTheory.Bicategory.Adjunction.prodAdj

section Atoms

variable {B : Type u} [Bicategory.{w, v} B]

section Assoc

variable {a b c d : B}
variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : b ⟶ c} {r₂ : c ⟶ b} {l₃ : c ⟶ d} {r₃ : d ⟶ c}

@[conjugate]
theorem associator_inv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) :
    conjugateEquiv ((adj₁.comp adj₂).comp adj₃) (adj₁.comp (adj₂.comp adj₃))
        (α_ l₁ l₂ l₃).inv = (α_ r₃ r₂ r₁).inv :=
  inv_of _ _ (α_ l₁ l₂ l₃) (α_ r₃ r₂ r₁) (conjugateEquiv_associator_hom adj₁ adj₂ adj₃)

end Assoc

section Unitors

variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

@[conjugate]
theorem rightUnitor_hom (adj : l ⊣ r) :
    conjugateEquiv adj (adj.comp (Adjunction.id d)) (ρ_ l).hom = (λ_ r).inv := by
  simpa using conjugateEquiv_comp_id_right_apply adj adj (𝟙 l)

@[conjugate]
theorem leftUnitor_hom (adj : l ⊣ r) :
    conjugateEquiv adj ((Adjunction.id c).comp adj) (λ_ l).hom = (ρ_ r).inv := by
  simpa using conjugateEquiv_id_comp_right_apply adj adj (𝟙 l)

@[conjugate]
theorem rightUnitor_inv (adj : l ⊣ r) :
    conjugateEquiv (adj.comp (Adjunction.id d)) adj (ρ_ l).inv = (λ_ r).hom :=
  inv_of' _ _ (ρ_ l) (λ_ r) (rightUnitor_hom adj)

@[conjugate]
theorem leftUnitor_inv (adj : l ⊣ r) :
    conjugateEquiv ((Adjunction.id c).comp adj) adj (λ_ l).inv = (ρ_ r).hom :=
  inv_of' _ _ (λ_ l) (ρ_ r) (leftUnitor_hom adj)

end Unitors

end Atoms

end CategoryTheory.Bicategory.Conjugate

end
