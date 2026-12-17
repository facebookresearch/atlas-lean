/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Cancellation of an actual intermediate augmentation in shifted composition

An isomorphic intermediate augmentation cancels between two shifted
morphisms. The proof uses the native shifted associativity and degree-zero
constructors, so the degree sum is the native second-plus-first convention.
It introduces no coefficient sign or new shift equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShiftedHom

universe u v

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
  {X P Q Y Z : C} {a b c : ℤ}

/-- The actual middle isomorphism cancels in native shifted composition. -/
theorem comp_cancel_middle (r : X ⟶ P) (q : Q ⟶ Y) [IsIso q]
    (x : ShiftedHom P Q a) (y : ShiftedHom Q Z b) (h : b + a = c) :
    ShiftedHom.comp (X := X) (Y := Y) (Z := Z) (a := a) (b := b) (c := c)
      (r ≫ x ≫ q⟦a⟧') (inv q ≫ y) h = r ≫ x.comp y h := by
  let r₀ : ShiftedHom X P (0 : ℤ) := ShiftedHom.mk₀ (0 : ℤ) rfl r
  let q₀ : ShiftedHom Q Y (0 : ℤ) := ShiftedHom.mk₀ (0 : ℤ) rfl q
  let q₁ : ShiftedHom Y Q (0 : ℤ) := ShiftedHom.mk₀ (0 : ℤ) rfl (inv q)
  have hx : r ≫ x ≫ q⟦a⟧' = r₀.comp (x.comp q₀ (zero_add a)) (add_zero a) := by
    simp only [r₀, q₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]
  have hy : inv q ≫ y = q₁.comp y (add_zero b) := by
    simp only [q₁, ShiftedHom.mk₀_comp]
  have hq : q₀.comp (q₁.comp y (add_zero b)) (add_zero b) = y := by
    rw [← ShiftedHom.comp_assoc q₀ q₁ y rfl (add_zero b) (by simp)]
    simp only [q₀, q₁, ShiftedHom.mk₀_comp_mk₀, IsIso.hom_inv_id,
      ShiftedHom.mk₀_id_comp]
  have hm : (x.comp q₀ (zero_add a)).comp (q₁.comp y (add_zero b)) h = x.comp y h := by
    rw [ShiftedHom.comp_assoc x q₀ (q₁.comp y (add_zero b))
      (zero_add a) (add_zero b) (by simpa using h), hq]
  rw [hx, hy, ShiftedHom.comp_assoc r₀ (x.comp q₀ (zero_add a))
    (q₁.comp y (add_zero b)) (add_zero a) h (by simpa using h), hm]
  simp only [r₀, ShiftedHom.mk₀_comp]

end CategoryTheory.ShiftedHom
