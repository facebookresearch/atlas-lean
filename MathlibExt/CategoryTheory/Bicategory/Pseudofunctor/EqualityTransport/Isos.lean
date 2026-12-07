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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import MathlibExt.CategoryTheory.Transport.EqualityIsos

/-! # Identifying an actual chosen Iso with its full equality transport -/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe u v w uX vX wX uY vY wY

/-- The actual bicategorical left action preserves both equality-Iso directions. -/
theorem isEqualityTransport_whiskerLeft {B : Type u} [Bicategory.{w, v} B]
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {E : g ≅ h}
    (hE : IsEqualityTransport E) : IsEqualityTransport (whiskerLeftIso f E) := by
  rcases hE with ⟨p, rfl⟩
  cases p
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  exact whiskerLeft_id f g

/-- The entire right action preserves the same equality-Iso construction. -/
theorem isEqualityTransport_whiskerRight {B : Type u} [Bicategory.{w, v} B]
    {a b c : B} {f g : a ⟶ b} {E : f ≅ g} (hE : IsEqualityTransport E)
    (h : b ⟶ c) : IsEqualityTransport (whiskerRightIso E h) := by
  rcases hE with ⟨p, rfl⟩
  cases p
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  exact id_whiskerRight f h

/-- The entire local action of a pseudofunctor preserves an actual equality Iso. -/
theorem isEqualityTransport_map₂Iso {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y] (P : X ⥤ᵖ Y)
    {a b : X} {f g : a ⟶ b} {E : f ≅ g} (hE : IsEqualityTransport E) :
    IsEqualityTransport (P.map₂Iso E) := by
  rcases hE with ⟨p, rfl⟩
  cases p
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  exact P.map₂_id f

/-- Complete endpoint rebase preserves the actual hom naturality's equality-Iso property. -/
theorem isEqualityTransport_rebaseHomNat
    {X : Type uX} [Bicategory.{wX, vX} X] {Y : Type uY} [Bicategory.{wY, vY} Y]
    {F F' G G' : X ⥤ᵖ Y} (hF : F = F') (hG : G = G')
    (E : Bicategory.Equivalence F' G') {a b : X} (u : a ⟶ b)
    (hE : IsEqualityTransport (E.hom.naturality u)) :
    IsEqualityTransport ((Bicategory.Equivalence.rebase hF hG E).hom.naturality u) := by
  cases hF
  cases hG
  exact hE

/-- The same whole endpoint rebase retains the original chosen inverse naturality. -/
theorem isEqualityTransport_rebaseInvNat
    {X : Type uX} [Bicategory.{wX, vX} X] {Y : Type uY} [Bicategory.{wY, vY} Y]
    {F F' G G' : X ⥤ᵖ Y} (hF : F = F') (hG : G = G')
    (E : Bicategory.Equivalence F' G') {a b : X} (u : a ⟶ b)
    (hE : IsEqualityTransport (E.inv.naturality u)) :
    IsEqualityTransport ((Bicategory.Equivalence.rebase hF hG E).inv.naturality u) := by
  cases hF
  cases hG
  exact hE

/-- The chosen strict left unitor is its full equality transport. -/
theorem isEqualityTransport_leftUnitor {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} (f : a ⟶ b) : IsEqualityTransport (λ_ f) :=
  ⟨Bicategory.Strict.id_comp f, Bicategory.Strict.leftUnitor_eqToIso f⟩

/-- The chosen strict right unitor is the same whole equality transport. -/
theorem isEqualityTransport_rightUnitor {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b : B} (f : a ⟶ b) : IsEqualityTransport (ρ_ f) :=
  ⟨Bicategory.Strict.comp_id f, Bicategory.Strict.rightUnitor_eqToIso f⟩

/-- The complete chosen strict associator is retained as its equality transport. -/
theorem isEqualityTransport_associator {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsEqualityTransport (α_ f g h) :=
  ⟨Bicategory.Strict.assoc f g h, Bicategory.Strict.associator_eqToIso f g h⟩

end CategoryTheory
