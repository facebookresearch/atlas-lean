/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Grothendieck
public import MathlibExt.CategoryTheory.IsEqualityMorphism

/-!
# Canonical equality transports in categories

An arrow is a canonical equality transport when it is eqToHom of an equality of its actual endpoints. Composition,
functor maps and both opposite operations retain these transports, including the Grothendieck map of a diagram equality.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u v w uC vC uF vF uE vE uI uD vD uA vA uB vB uP vP

open CategoryTheory Opposite

attribute [local instance] CategoryTheory.Cat.category

namespace CategoryTheory.Grothendieck

/-- The canonical Grothendieck map of a whole diagram equality is an equality morphism. -/
theorem isEqualityMorphism_map_eqToHom {A : Type uI} [Category.{vF} A]
    {F G : A ⥤ Cat.{vE,uE}} (h : F = G) :
    IsEqualityMorphism (Grothendieck.map (eqToHom h)).toCatHom := by
  cases h
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Grothendieck.map_id_eq]
  rfl

end CategoryTheory.Grothendieck

namespace CategoryTheory.FullOppositeTransport

/-- Compatibility name for the canonical equality-morphism predicate. -/
abbrev EqTransport {E : Type uE} [Category.{vE} E] {X Y : E} (f : X ⟶ Y) : Prop :=
  IsEqualityMorphism f

theorem EqTransport.eq {E : Type uE} [Category.{vE} E] {X Y : E} {f g : X ⟶ Y}
    (hf : EqTransport f) (hg : EqTransport g) : f = g :=
  isEqualityMorphism_eq hf hg

theorem EqTransport.of_eqToHom {E : Type uE} [Category.{vE} E] {X Y : E} (h : X = Y) :
    EqTransport (eqToHom h) := isEqualityMorphism_eqToHom h

theorem EqTransport.of_eq {E : Type uE} [Category.{vE} E] {X Y : E} {f g : X ⟶ Y}
    (h : f = g) (hg : EqTransport g) : EqTransport f :=
  isEqualityMorphism_of_eq h hg

theorem EqTransport.of_functor_eq {A B : Type uI} [Category.{vF} A] [Category.{vF} B]
    {P Q : A ⥤ B} (h : P = Q) (hq : EqTransport Q.toCatHom) :
    EqTransport P.toCatHom := by
  cases h
  exact hq

theorem functor_toCatHom_eq {A B : Type uI} [Category.{vF} A] [Category.{vF} B]
    {P Q : A ⥤ B} (h : P = Q) : P.toCatHom = Q.toCatHom := by
  cases h
  rfl

theorem catHom_toFunctor_eq {A B : Cat.{vF,uI}} {f g : A ⟶ B} (h : f = g) :
    f.toFunctor = g.toFunctor := by
  cases h
  rfl

theorem EqTransport.comp {E : Type uE} [Category.{vE} E] {X Y Z : E}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : EqTransport f) (hg : EqTransport g) :
    EqTransport (f ≫ g) := isEqualityMorphism_comp hf hg

theorem EqTransport.map {A : Type uI} [Category.{vF} A]
    {E : Type uE} [Category.{vE} E] (K : A ⥤ E) {X Y : A} {f : X ⟶ Y}
    (hf : EqTransport f) : EqTransport (K.map f) :=
  isEqualityMorphism_map K hf

theorem EqTransport.op {E : Type uE} [Category.{vE} E] {X Y : E} {f : X ⟶ Y}
    (hf : EqTransport f) : EqTransport f.op := isEqualityMorphism_op hf

theorem EqTransport.unop {E : Type uE} [Category.{vE} E] {X Y : Eᵒᵖ} {f : X ⟶ Y}
    (hf : EqTransport f) : EqTransport f.unop := isEqualityMorphism_unop hf

theorem EqTransport.eqFunctor_app {A : Type uI} [Category.{vF} A]
    {E : Type uE} [Category.{vE} E] {F G : A ⥤ E} (h : F = G) (X : A) :
    EqTransport ((eqToHom h).app X) := by
  rw [eqToHom_app]
  exact EqTransport.of_eqToHom _

theorem EqTransport.eqFunctor_app_cat (A : Cat.{vF,uI})
    {E : Type uE} [Category.{vE} E] {F G : A ⥤ E} (h : F = G) (X : A) :
    EqTransport ((eqToHom h).app X) := by
  rw [eqToHom_app]
  exact EqTransport.of_eqToHom _

theorem EqTransport.transport_toCatHom {A : Type uI} [Category.{vF} A]
    {F G : A ⥤ Cat.{vE,uE}} (h : F = G) :
    EqTransport (Grothendieck.map (eqToHom h)).toCatHom :=
  Grothendieck.isEqualityMorphism_map_eqToHom h

end CategoryTheory.FullOppositeTransport
