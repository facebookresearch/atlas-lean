/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ShiftedHomCancellation

/-!
# Terminal augmentation cancellation in native shifted composition

An actual intermediate isomorphism cancels before the original terminal
augmentation. The existing shifted cancellation and native degree-zero
associativity retain the second-plus-first degree sum in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.ShiftedHom

universe u v

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
  {X Y Q Z T : C} {a b c : ℤ}

/-- An actual middle inverse cancels while retaining the original terminal augmentation. -/
theorem comp_cancel_middle_terminal (q : Y ⟶ Q) [IsIso q] (r : Z ⟶ T)
    (x : ShiftedHom X Q a) (y : ShiftedHom Q Z b) (h : b + a = c) :
    ShiftedHom.comp (X := X) (Y := Y) (Z := T) (a := a) (b := b) (c := c)
      (x ≫ (inv q)⟦a⟧') (q ≫ y ≫ r⟦b⟧') h = x.comp y h ≫ r⟦c⟧' := by
  have hm := comp_cancel_middle (𝟙 X) (inv q) x (y ≫ r⟦b⟧') h
  simp only [Category.id_comp, IsIso.inv_inv, Category.assoc] at hm
  let r₀ : ShiftedHom Z T (0 : ℤ) := ShiftedHom.mk₀ (0 : ℤ) rfl r
  have ht := ShiftedHom.comp_assoc x y r₀ h (zero_add b) (by simpa using h)
  exact hm.trans (by simpa only [r₀, ShiftedHom.comp_mk₀] using ht.symm)

end CategoryTheory.ShiftedHom
