/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Naturality of internal currying

The components of the currying comparison are Mathlib's `ihomCurryIso A B X`.
Only `A`, `B`, and the chosen tensor object `A ⊗ B` are required to be closed.
-/

@[expose] public section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For closed `A`, `B`, and `A ⊗ B`, internal currying commutes with a target map
`f : X ⟶ Y`: postcomposition by `[A ⊗ B, f]` before currying equals postcomposition
by `[B, [A, f]]` afterwards. -/
@[reassoc]
theorem ihomCurry_naturality (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)]
    {X Y : C} (f : X ⟶ Y) :
    (ihom (A ⊗ B)).map f ≫ ihomCurry A B Y =
      ihomCurry A B X ≫ (ihom B).map ((ihom A).map f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right]
  rw [uncurry_uncurry_ihomCurry, uncurry_uncurry_ihomCurry]
  rw [associator_inv_naturality_right_assoc, ihom.ev_naturality]
  simp only [Category.assoc]

/-- For closed `A`, `B`, and `A ⊗ B`, the natural isomorphism
`[A ⊗ B, -] ≅ [B, [A, -]]`, with forward components `ihomCurry A B X`
and inverse components `ihomUncurry A B X`. -/
@[simps! hom_app inv_app]
def ihomCurryNatIso (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)] :
    ihom (A ⊗ B) ≅ ihom A ⋙ ihom B :=
  NatIso.ofComponents (fun X ↦ ihomCurryIso A B X) (ihomCurry_naturality A B)

end CategoryTheory.MonoidalClosed
