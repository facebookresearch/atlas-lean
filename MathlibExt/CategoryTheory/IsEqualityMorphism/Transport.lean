/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import MathlibExt.CategoryTheory.IsEqualityMorphism
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Bicategory.Basic
public import MathlibExt.CategoryTheory.Transport.EqualityIsos

/-!
# Equality morphisms, whole isomorphisms and heterogeneous equality

The canonical equality-morphism predicate retains the actual endpoint witness.
These whole-Iso, whiskering, tensor and heterogeneous-equality laws use that
predicate and the ordinary equality-transport APIs.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory
open scoped Bicategory

universe u v w

/-- A chosen whole Iso is an equality transport exactly when its hom is. -/
theorem isEqualityTransport_iff_isEqualityMorphism_hom {A : Type*} [Category A]
    {X Y : A} {I : X ≅ Y} : IsEqualityTransport I ↔ IsEqualityMorphism I.hom := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, Iso.ext hh⟩

/-- The full selected Iso supplies its actual forward equality transport. -/
theorem isEqualityMorphism_hom {C : Type u} [Category.{v} C]
    {a b : C} {E : a ≅ b} (hE : IsEqualityTransport E) : IsEqualityMorphism E.hom := by
  exact isEqualityTransport_iff_isEqualityMorphism_hom.mp hE

/-- Its same actual inverse is retained as the opposite equality transport. -/
theorem isEqualityMorphism_inv {C : Type u} [Category.{v} C]
    {a b : C} {E : a ≅ b} (hE : IsEqualityTransport E) : IsEqualityMorphism E.inv := by
  rcases hE with ⟨h, rfl⟩
  exact ⟨h.symm, rfl⟩

/-- The original chosen inverse of an Iso is determined by its actual equality hom. -/
theorem isEqualityTransport_of_hom {C : Type u} [Category.{v} C]
    {a b : C} {E : a ≅ b} (hE : IsEqualityMorphism E.hom) : IsEqualityTransport E := by
  exact isEqualityTransport_iff_isEqualityMorphism_hom.mpr hE

/-- Heterogeneous equality of the whole Isos retains the same hom property. -/
theorem IsEqualityMorphism.of_iso_heq
    {A : Type*} [Category A] {X Y X' Y' : A}
    {I : X ≅ Y} {J : X' ≅ Y'}
    (hJ : IsEqualityMorphism J.hom) (hX : X = X') (hY : Y = Y')
    (hIJ : HEq I J) : IsEqualityMorphism I.hom := by
  subst hX
  subst hY
  have h : I = J := eq_of_heq hIJ
  subst J
  exact hJ

/-- Left whiskering preserves the complete actual equality morphism. -/
theorem isEqualityMorphism_whiskerLeft {B : Type u} [Bicategory.{w, v} B]
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h}
    (hη : IsEqualityMorphism η) : IsEqualityMorphism (f ◁ η) := by
  rcases hη with ⟨p, rfl⟩
  exact ⟨congrArg (fun k => f ≫ k) p, Bicategory.whiskerLeft_eqToHom f p⟩

/-- Right whiskering preserves the same actual equality morphism and complete parents. -/
theorem isEqualityMorphism_whiskerRight {B : Type u} [Bicategory.{w, v} B]
    {a b c : B} {f g : a ⟶ b} {η : f ⟶ g}
    (hη : IsEqualityMorphism η) (h : b ⟶ c) : IsEqualityMorphism (η ▷ h) := by
  rcases hη with ⟨p, rfl⟩
  exact ⟨congrArg (fun k => k ≫ h) p, Bicategory.eqToHom_whiskerRight p h⟩

/-- Tensor products preserve equality-induced morphisms. -/
theorem isEqualityMorphism_tensor
    {A : Type*} [Category A] [MonoidalCategory A]
    {X X' Y Y' : A} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsEqualityMorphism f) (hg : IsEqualityMorphism g) :
    IsEqualityMorphism (f ⊗ₘ g) := by
  obtain ⟨e₁, rfl⟩ := hf
  obtain ⟨e₂, rfl⟩ := hg
  cases e₁
  cases e₂
  exact ⟨rfl, by simp⟩

/-- An equality-induced right factor is transparent to heterogeneous equality. -/
theorem heq_comp_right_of_isEqualityMorphism
    {A : Type*} [Category A] {X Y Z : A}
    (f : X ⟶ Y) {g : Y ⟶ Z} (hg : IsEqualityMorphism g) :
    HEq (f ≫ g) f := by
  obtain ⟨h, rfl⟩ := hg
  exact comp_eqToHom_heq f h

/-- The inverse of an equality-induced Iso is equality-induced. -/
theorem isEqualityMorphism_isoInv {A : Type*} [Category A]
    {X Y : A} {I : X ≅ Y} (h : IsEqualityMorphism I.hom) :
    IsEqualityMorphism I.inv := by
  exact isEqualityMorphism_inv (isEqualityTransport_of_hom h)

/-- An Iso-conjugated morphism is equality-induced when its middle square
commutes with the equality transport. -/
theorem isEqualityMorphism_iso_conjugation_of_square
    {A : Type*} [Category A] {X Y X₀ Y₀ : A}
    (s : X ≅ X₀) (t : Y ≅ Y₀) (φ : X₀ ⟶ Y₀)
    (h : X = Y) (hsquare : s.hom ≫ φ = eqToHom h ≫ t.hom) :
    IsEqualityMorphism (s.hom ≫ (φ ≫ t.inv)) := by
  refine ⟨h, ?_⟩
  rw [← Category.assoc, hsquare]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Heterogeneously equal horizontal morphisms form a naturality square
against equality-induced vertical sides. -/
private theorem isEqualityMorphism_naturality_of_heq
    {A : Type*} [Category A]
    {X X' Y Y' : A}
    (f : X ⟶ Y) (b : Y ⟶ Y') (a : X ⟶ X') (g : X' ⟶ Y')
    (h : HEq f g) (ha : IsEqualityMorphism a) (hb : IsEqualityMorphism b) :
    f ≫ b = a ≫ g := by
  obtain ⟨hA, rfl⟩ := ha
  obtain ⟨hB, rfl⟩ := hb
  cases hA
  cases hB
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using eq_of_heq h

/-- A naturality square with equality-induced vertical sides identifies its
two horizontal morphisms heterogeneously. -/
private theorem heq_of_isEqualityMorphism_naturality
    {A : Type*} [Category A]
    {X X' Y Y' : A}
    (f : X ⟶ Y) (b : Y ⟶ Y') (a : X ⟶ X') (g : X' ⟶ Y')
    (h : f ≫ b = a ≫ g)
    (ha : IsEqualityMorphism a) (hb : IsEqualityMorphism b) : HEq f g := by
  obtain ⟨hA, rfl⟩ := ha
  obtain ⟨hB, rfl⟩ := hb
  cases hA
  cases hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using heq_of_eq h

/-- A square with equality-induced vertical sides is exactly heterogeneous
equality of its horizontal morphisms. -/
theorem isEqualityMorphism_naturality_iff_heq
    {A : Type*} [Category A]
    {X X' Y Y' : A}
    (f : X ⟶ Y) (b : Y ⟶ Y') (a : X ⟶ X') (g : X' ⟶ Y')
    (ha : IsEqualityMorphism a) (hb : IsEqualityMorphism b) :
    f ≫ b = a ≫ g ↔ HEq f g := by
  constructor
  · intro h
    exact heq_of_isEqualityMorphism_naturality f b a g h ha hb
  · intro h
    exact isEqualityMorphism_naturality_of_heq f b a g h ha hb

/-- Equality-induced outer flanks are transparent to heterogeneous equality. -/
theorem heq_comp_cancel_of_isEqualityMorphism_early
    {A : Type*} [Category A]
    {X X₀ Y₀ Y W Z : A}
    (s : X ⟶ X₀) (m : X₀ ⟶ Y₀) (t : Y₀ ⟶ Y)
    (w : W ⟶ Z)
    (hs : IsEqualityMorphism s) (ht : IsEqualityMorphism t) :
    HEq (s ≫ (m ≫ t)) w ↔ HEq m w := by
  obtain ⟨hS, rfl⟩ := hs
  obtain ⟨hT, rfl⟩ := ht
  rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

end CategoryTheory
