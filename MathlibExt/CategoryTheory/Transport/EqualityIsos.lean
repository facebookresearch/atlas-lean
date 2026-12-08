/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Products.Basic

/-! # Isomorphisms given by equality transport -/

@[expose] public section

namespace CategoryTheory

open Category

universe u v uY vY

/-- A property of a selected Iso: both directions are its actual equality transport. -/
def IsEqualityTransport {C : Type u} [Category.{v} C] {a b : C} (E : a ≅ b) : Prop :=
  ∃ h : a = b, E = eqToIso h

/-- The complete equality Iso has this property with its original witness. -/
theorem isEqualityTransport_eqToIso {C : Type u} [Category.{v} C]
    {a b : C} (h : a = b) : IsEqualityTransport (eqToIso h) := ⟨h, rfl⟩

/-- The actual reflexive Iso keeps its reflexive equality witness. -/
theorem isEqualityTransport_refl {C : Type u} [Category.{v} C] (a : C) :
    IsEqualityTransport (Iso.refl a) := ⟨rfl, rfl⟩

/-- Two actual equality Isos retain both directions of their complete product. -/
theorem isEqualityTransport_prod {C : Type u} [Category.{v} C]
    {D : Type uY} [Category.{vY} D] {a b : C} {c d : D}
    {E : a ≅ b} {U : c ≅ d} (hE : IsEqualityTransport E) (hU : IsEqualityTransport U) :
    IsEqualityTransport (E.prod U) := by
  rcases hE with ⟨p, rfl⟩
  rcases hU with ⟨q, rfl⟩
  cases p
  cases q
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  rfl

/-- The same selected opposite Iso keeps the opposite equality transport. -/
theorem isEqualityTransport_symm {C : Type u} [Category.{v} C]
    {a b : C} {E : a ≅ b} (hE : IsEqualityTransport E) : IsEqualityTransport E.symm := by
  rcases hE with ⟨h, rfl⟩
  exact ⟨h.symm, rfl⟩

/-- Both actual selected equality Isos retain their entire chronological composition. -/
theorem isEqualityTransport_trans {C : Type u} [Category.{v} C]
    {a b c : C} {E : a ≅ b} {U : b ≅ c}
    (hE : IsEqualityTransport E) (hU : IsEqualityTransport U) :
    IsEqualityTransport (E ≪≫ U) := by
  rcases hE with ⟨h, rfl⟩
  rcases hU with ⟨k, rfl⟩
  refine ⟨h.trans k, ?_⟩
  apply Iso.ext
  exact eqToHom_trans h k

/-- A complete ordinary functor preserves the same whole equality Iso. -/
theorem isEqualityTransport_mapIso {C : Type u} [Category.{v} C]
    {D : Type uY} [Category.{vY} D] (F : C ⥤ D)
    {a b : C} {E : a ≅ b} (hE : IsEqualityTransport E) :
    IsEqualityTransport (F.mapIso E) := by
  rcases hE with ⟨h, rfl⟩
  cases h
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  exact F.map_id a

end CategoryTheory
