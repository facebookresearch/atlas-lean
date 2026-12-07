/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic

/-!
# Transport of the forward cell of an adjoint equivalence

An isomorphism replaces the forward cell while retaining the selected inverse.
The original unit and counit are transported by their exact whiskered records.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Replace the forward cell along an isomorphism, retaining the selected inverse. -/
def changeHom (e : a ≌ b) {f : a ⟶ b} (i : f ≅ e.hom) : a ≌ b :=
  (e.symm.changeInv i).symm

/-- Forward transport uses the same complete inverse-transport construction. -/
theorem changeHom_record (e : a ≌ b) {f : a ⟶ b} (i : f ≅ e.hom) :
    e.changeHom i = (e.symm.changeInv i).symm := rfl

/-- The forward cell is the specified replacement. -/
@[simp] theorem changeHom_hom (e : a ≌ b) {f : a ⟶ b} (i : f ≅ e.hom) :
    (e.changeHom i).hom = f := rfl

/-- Forward transport preserves the selected inverse cell. -/
@[simp] theorem changeHom_inv (e : a ≌ b) {f : a ⟶ b} (i : f ≅ e.hom) :
    (e.changeHom i).inv = e.inv := rfl

/-- The unit is transported along the original comparison and inverse cell. -/
@[simp] theorem changeHom_unit (e : a ≌ b) {f : a ⟶ b} (i : f ≅ e.hom) :
    (e.changeHom i).unit =
      e.unit ≪≫ Bicategory.whiskerRightIso i.symm e.inv := rfl

/-- The counit is transported along the original inverse cell and comparison. -/
@[simp] theorem changeHom_counit (e : a ≌ b) {f : a ⟶ b} (i : f ≅ e.hom) :
    (e.changeHom i).counit =
      Bicategory.whiskerLeftIso e.inv i ≪≫ e.counit := rfl

end CategoryTheory.Bicategory.Equivalence
