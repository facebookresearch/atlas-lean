/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Complete evaluation of an arbitrary internally curried map

Both actual inverse transposes and the original associator recover
the uncurried morphism, for every source object. Only the original
monoidal closed structure is used.
-/

@[expose] public section

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosed
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Two full evaluations of the internally curried map recover the original uncurried morphism. -/
theorem uncurry_currying_comp (A B X K : C) (f : K ⟶ (ihom (A ⊗ B)).obj X) :
    uncurry (uncurry (f ≫ (ihomCurryIso A B X).hom)) = (α_ A B K).inv ≫ uncurry f := by
  change uncurry (uncurry (f ≫ ihomCurry A B X)) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, ← uncurry_eq]

end CategoryTheory.MonoidalClosed
