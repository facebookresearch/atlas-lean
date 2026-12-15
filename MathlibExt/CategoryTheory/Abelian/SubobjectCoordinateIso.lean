/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic

/-! # Component isomorphisms on actual subobject representatives -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.Subobject

open Category

variable {C : Type u} [Category.{v} C] {X Y : C}

/-- Equality of actual subobjects transports their native arrows. -/
@[reassoc]
theorem coordinate_eqToHom_arrow {A B : Subobject X} (h : A = B) :
    eqToHom (congrArg (fun P : Subobject X => (P : C)) h) ≫ B.arrow = A.arrow := by
  subst h
  simp

/-- A component isomorphism and its earned subobject image equality give the
isomorphism between the actual subobject representatives. -/
def coordinateIso (e : X ≅ Y) (A : Subobject X) (B : Subobject Y)
    (h : (Subobject.map e.hom).obj A = B) : (A : C) ≅ (B : C) :=
  (Subobject.underlyingIso (A.arrow ≫ e.hom)).symm ≪≫
    eqToIso (congrArg (fun P : Subobject Y => (P : C))
      (by simpa only [← Subobject.map_mk, Subobject.mk_arrow] using h))

@[reassoc (attr := simp)]
theorem coordinateIso_arrow (e : X ≅ Y) (A : Subobject X) (B : Subobject Y)
    (h : (Subobject.map e.hom).obj A = B) :
    (coordinateIso e A B h).hom ≫ B.arrow = A.arrow ≫ e.hom := by
  dsimp [coordinateIso]
  rw [Category.assoc, coordinate_eqToHom_arrow, Subobject.underlyingIso_arrow]

end CategoryTheory.Subobject
