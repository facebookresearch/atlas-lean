/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.EqToHom

/-!
# Equality morphisms in ordinary categories

A morphism is an equality morphism when it is the canonical transport of
an equality of its actual endpoints. The original predicate and its identity
and composition lemmas are shared by the bicategorical mate and ordinary
Grothendieck interfaces. Functors and both opposite operations preserve the
same predicate and its complete endpoint witness.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u v w uD vD

namespace CategoryTheory

/-- The selected morphism is its actual equality transport. -/
def IsEqualityMorphism {C : Type u} [Category.{v} C] {a b : C} (f : a ⟶ b) : Prop :=
  ∃ h : a = b, f = eqToHom h

/-- The actual equality morphism keeps its original full witness. -/
theorem isEqualityMorphism_eqToHom {C : Type u} [Category.{v} C]
    {a b : C} (h : a = b) : IsEqualityMorphism (eqToHom h) := ⟨h, rfl⟩

/-- Two actual equality morphisms retain their entire composition and parent joins. -/
theorem isEqualityMorphism_comp {C : Type u} [Category.{v} C]
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsEqualityMorphism f) (hg : IsEqualityMorphism g) :
    IsEqualityMorphism (f ≫ g) := by
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  exact ⟨p.trans q, eqToHom_trans p q⟩

/-- Two equality morphisms with the same endpoints are the same morphism. -/
theorem isEqualityMorphism_eq {C : Type u} [Category.{v} C]
    {a b : C} {f g : a ⟶ b} (hf : IsEqualityMorphism f) (hg : IsEqualityMorphism g) :
    f = g := by
  rcases hf with ⟨h, rfl⟩
  rcases hg with ⟨k, rfl⟩
  rfl

/-- Equality of whole arrows preserves the original equality-morphism witness. -/
theorem isEqualityMorphism_of_eq {C : Type u} [Category.{v} C]
    {a b : C} {f g : a ⟶ b} (h : f = g) (hg : IsEqualityMorphism g) :
    IsEqualityMorphism f := by
  cases h
  exact hg

/-- A functor retains the full equality of both actual endpoints. -/
theorem isEqualityMorphism_map {C : Type u} [Category.{v} C]
    {D : Type uD} [Category.{vD} D] (F : C ⥤ D) {a b : C} {f : a ⟶ b}
    (hf : IsEqualityMorphism f) : IsEqualityMorphism (F.map f) := by
  rcases hf with ⟨h, rfl⟩
  exact ⟨congrArg F.obj h, eqToHom_map F h⟩

/-- Taking the opposite retains the complete original endpoint equality. -/
theorem isEqualityMorphism_op {C : Type u} [Category.{v} C]
    {a b : C} {f : a ⟶ b} (hf : IsEqualityMorphism f) : IsEqualityMorphism f.op := by
  rcases hf with ⟨h, rfl⟩
  exact ⟨congrArg Opposite.op h.symm, eqToHom_op h⟩

/-- Removing the opposite retains the same complete endpoint equality. -/
theorem isEqualityMorphism_unop {C : Type u} [Category.{v} C]
    {a b : Cᵒᵖ} {f : a ⟶ b} (hf : IsEqualityMorphism f) : IsEqualityMorphism f.unop := by
  rcases hf with ⟨h, rfl⟩
  exact ⟨congrArg Opposite.unop h.symm, eqToHom_unop h⟩

end CategoryTheory
