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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Explicit associator words of the SAME two adjunction zigzags

These are the actual complete standard bicategorical pastings. Their
canonical middle comparisons are the same associator and its inverse,
with no invertibility premise on either supplied unit/counit cell.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
universe u v w

@[expose] public section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- The SAME left zigzag reads the full unit/associator/counit word. -/
theorem leftZigzag_assoc_word (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by bicategory

/-- The SAME opposite zigzag reads the full unit/inverse-associator/counit word. -/
theorem rightZigzag_assoc_word (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by bicategory

end CategoryTheory.Bicategory
