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

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.EqToHom

/-!
# Isomorphism composition over equal category carriers

Both category dictionaries and their objects stay separate in the statement.
This permits transport of full isomorphisms without identifying their carriers
by unfolding a presentation or an opposite-category abbreviation.
-/

@[expose] public section

namespace CategoryTheory

universe vC uC

/-- An `eqToIso` prefix is invisible up to `HEq`. -/
theorem heq_eqToIso_trans {C : Type*} [Category C] {X Y Z : C} (p : X = Y) (I : Y ≅ Z) :
    HEq (eqToIso p ≪≫ I) I := by
  subst p; simp

/-- An `eqToIso` on either side is invisible up to `HEq`. -/
theorem heq_eqToIso_sandwich {C : Type*} [Category C] {X Y Z W : C} (p : X = Y) (I : Y ≅ Z)
    (q : Z = W) : HEq (eqToIso p ≪≫ I ≪≫ eqToIso q) I := by
  subst p; subst q; simp

/-- An equality cap on the target retains the entire isomorphism. -/
theorem Iso.trans_eqToIso_heq {C : Type uC} [Category.{vC} C]
    {a b c : C} (i : a ≅ b) (h : b = c) : HEq (i ≪≫ eqToIso h) i := by
  cases h
  simp only [eqToIso_refl, Iso.trans_refl]
  rfl

/-- Full composition respects a transport of the category and all three objects. -/
theorem heq_iso_trans_categories
    {C C' : Type uC} {cC : Category.{vC} C} {cC' : Category.{vC} C'}
    {X Y Z : C} {X' Y' Z' : C'}
    (hC : C = C') (hCategory : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y') (hZ : HEq Z Z')
    {I : @Iso C cC X Y} {J : @Iso C cC Y Z}
    {K : @Iso C' cC' X' Y'} {L : @Iso C' cC' Y' Z'}
    (hI : HEq I K) (hJ : HEq J L) :
    HEq (@Iso.trans C cC X Y Z I J) (@Iso.trans C' cC' X' Y' Z' K L) := by
  cases hC
  cases hCategory
  cases hX
  cases hY
  cases hZ
  cases hI
  cases hJ
  rfl

/-- Inversion respects the same complete category and object transport. -/
theorem heq_iso_symm_categories
    {C C' : Type uC} {cC : Category.{vC} C} {cC' : Category.{vC} C'}
    {X Y : C} {X' Y' : C'}
    (hC : C = C') (hCategory : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y')
    {I : @Iso C cC X Y} {J : @Iso C' cC' X' Y'}
    (hI : HEq I J) :
    HEq (@Iso.symm C cC X Y I) (@Iso.symm C' cC' X' Y' J) := by
  cases hC
  cases hCategory
  cases hX
  cases hY
  cases hI
  rfl

end CategoryTheory
