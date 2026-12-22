/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring

/-! # Carrier isomorphisms of internal ring objects -/

@[expose] public section

namespace CategoryTheory.RingObjCat

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A carrier isomorphism whose forward arrow preserves the ring operations is an internal
ring isomorphism. The underlying forward and inverse arrows are the two original arrows. -/
def isoMk {R S : RingObjCat C} (e : R.X ≅ S.X) [he : IsRingHom e.hom] : R ≅ S where
  hom := { hom := e.hom }
  inv :=
    { hom := e.inv
      isRingHom :=
        { toIsAddMonHom := inferInstance
          toIsMonHom := inferInstance } }
  hom_inv_id := RingObjCat.hom_ext e.hom_inv_id
  inv_hom_id := RingObjCat.hom_ext e.inv_hom_id

/-- The carrier forgetful functor for internal rings reflects isomorphisms. -/
theorem forget_reflectsIsomorphisms : (forget C).ReflectsIsomorphisms where
  reflects {R S} f hf := by
    let : IsIso f.hom := hf
    let e : R ≅ S := isoMk (asIso f.hom) (he := f.isRingHom)
    have h : e.hom = f := hom_ext rfl
    exact h ▸ e.isIso_hom

end CategoryTheory.RingObjCat
