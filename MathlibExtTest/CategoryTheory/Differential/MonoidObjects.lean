/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.MonoidObjects

/-!
# Consumers of the object-monoid description

These clients verify the constructor without an existing left-additive structure, object-monoid
recovery, and recovery of the original hom-set addition from canonical object monoids.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj

universe v u

namespace MonoidObjectsTest

section Objects

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [∀ X : C, AddMonObj X] [∀ X : C, IsCommAddMonObj X] {T X : C}

example : LeftAdditive C := LeftAdditive.ofAddMonoidObjects

example (f g : T ⟶ X) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    f + g = lift f g ≫ σ[X] := LeftAdditive.ofAddMonoidObjects_add f g

example (T X : C) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    (0 : T ⟶ X) = toUnit T ≫ ζ[X] := rfl

example (hfst : ∀ X Y : C, IsAddMonHom (fst X Y))
    (hsnd : ∀ X Y : C, IsAddMonHom (snd X Y)) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    CartesianLeftAdditive C := CartesianLeftAdditive.ofAddMonoidObjects hfst hsnd

example (X : C) :
    letI := LeftAdditive.ofAddMonoidObjects (C := C)
    CartesianLeftAdditive.addMonObj X = (inferInstance : AddMonObj X) :=
  LeftAdditive.ofAddMonoidObjects_object X

end Objects

section RoundTrip

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [LeftAdditive C] [CartesianLeftAdditive C] {T X : C}

example (f g : T ⟶ X) :
    (letI : ∀ X : C, AddMonObj X := fun X ↦ CartesianLeftAdditive.addMonObj X
     letI : ∀ X : C, IsCommAddMonObj X := fun X ↦ CartesianLeftAdditive.isCommAddMonObj X
     letI := LeftAdditive.ofAddMonoidObjects (C := C)
     f + g) = f + g := by
  have h := CartesianLeftAdditive.lift_addition f g
  let : ∀ X : C, AddMonObj X := fun X ↦ CartesianLeftAdditive.addMonObj X
  let : ∀ X : C, IsCommAddMonObj X := fun X ↦ CartesianLeftAdditive.isCommAddMonObj X
  let := LeftAdditive.ofAddMonoidObjects (C := C)
  exact h

example :
    (letI : ∀ X : C, AddMonObj X := fun X ↦ CartesianLeftAdditive.addMonObj X
     letI : ∀ X : C, IsCommAddMonObj X := fun X ↦ CartesianLeftAdditive.isCommAddMonObj X
     letI := LeftAdditive.ofAddMonoidObjects (C := C)
     (0 : T ⟶ X)) = 0 := by
  have h : toUnit T ≫ (0 : 𝟙_ C ⟶ X) = 0 := LeftAdditive.comp_zero _
  let : ∀ X : C, AddMonObj X := fun X ↦ CartesianLeftAdditive.addMonObj X
  let : ∀ X : C, IsCommAddMonObj X := fun X ↦ CartesianLeftAdditive.isCommAddMonObj X
  let := LeftAdditive.ofAddMonoidObjects (C := C)
  exact h

example :
    (letI : ∀ X : C, AddMonObj X := fun X ↦ CartesianLeftAdditive.addMonObj X
     letI : ∀ X : C, IsCommAddMonObj X := fun X ↦ CartesianLeftAdditive.isCommAddMonObj X
     letI := LeftAdditive.ofAddMonoidObjects (C := C)
     CartesianLeftAdditive C) := by
  let : ∀ X : C, AddMonObj X := fun X ↦ CartesianLeftAdditive.addMonObj X
  let : ∀ X : C, IsCommAddMonObj X := fun X ↦ CartesianLeftAdditive.isCommAddMonObj X
  have hfst : ∀ X Y : C, IsAddMonHom (fst X Y) := fun X Y ↦
    CartesianLeftAdditive.isAddMonHom_of_additive (CartesianLeftAdditive.fst_additive X Y)
  have hsnd : ∀ X Y : C, IsAddMonHom (snd X Y) := fun X Y ↦
    CartesianLeftAdditive.isAddMonHom_of_additive (CartesianLeftAdditive.snd_additive X Y)
  exact CartesianLeftAdditive.ofAddMonoidObjects hfst hsnd

#print axioms CategoryTheory.LeftAdditive.ofAddMonoidObjects_object

end RoundTrip

end MonoidObjectsTest
