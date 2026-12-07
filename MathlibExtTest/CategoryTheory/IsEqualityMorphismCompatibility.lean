/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.MorphismMates
import MathlibExt.CategoryTheory.Grothendieck.EqualityTransport
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The canonical equality-morphism API through both original imports

The original mate import retains its chosen Iso and equality-morphism APIs.
The Grothendieck compatibility import uses the same predicate. The concrete
integer coefficient nine and its genuine doubled image eighteen are both
nonidentity morphisms, and neither can be mistaken for equality transport.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u v w

open CategoryTheory

namespace CategoryTheory.IsEqualityMorphismCompatibility

/-- The native one-object category retains the complete integer coefficient. -/
abbrev coefficientCategory := SingleObj (Multiplicative ℤ)

/-- The nonidentity coefficient is the actual integer nine. -/
def coefficient : SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ) :=
  Multiplicative.ofAdd (9 : ℤ)

/-- The genuine coefficient functor doubles each original integer arrow. -/
def doubling : coefficientCategory ⥤ coefficientCategory :=
  SingleObj.mapHom (Multiplicative ℤ) (Multiplicative ℤ)
    { toFun x := x * x
      map_one' := one_mul _
      map_mul' x y := by simp only [mul_left_comm, mul_comm] }

/-- The full original coefficient is changed by the actual doubling functor. -/
theorem doubled_value : doubling.map coefficient = Multiplicative.ofAdd (18 : ℤ) := rfl

/-- The canonical predicate from the old mate import rejects the nonidentity coefficient. -/
theorem canonical_rejects_nonidentity :
    ¬ IsEqualityMorphism (C := coefficientCategory)
      (a := SingleObj.star (Multiplicative ℤ)) (b := SingleObj.star (Multiplicative ℤ))
      coefficient := by
  rintro ⟨h, hh⟩
  have hid : eqToHom h = 𝟙 (SingleObj.star (Multiplicative ℤ)) := by
    cases h
    rfl
  have zero : (9 : ℤ) = 0 :=
    congrArg (fun x : Multiplicative ℤ => x.toAdd) (hh.trans hid)
  exact (by decide : (9 : ℤ) ≠ 0) zero

/-- The original Grothendieck predicate rejects the same complete nonidentity coefficient. -/
theorem compatibility_rejects_nonidentity :
    ¬ FullOppositeTransport.EqTransport (E := coefficientCategory)
      (X := SingleObj.star (Multiplicative ℤ)) (Y := SingleObj.star (Multiplicative ℤ))
      coefficient := canonical_rejects_nonidentity

/-- The actual nonidentity projected coefficient is also outside the canonical predicate. -/
theorem canonical_rejects_doubled :
    ¬ IsEqualityMorphism (C := coefficientCategory)
      (a := SingleObj.star (Multiplicative ℤ)) (b := SingleObj.star (Multiplicative ℤ))
      (doubling.map coefficient) := by
  rintro ⟨h, hh⟩
  have hid : eqToHom h = 𝟙 (SingleObj.star (Multiplicative ℤ)) := by
    cases h
    rfl
  have zero : (18 : ℤ) = 0 :=
    congrArg (fun x : Multiplicative ℤ => x.toAdd) (hh.trans hid)
  exact (by decide : (18 : ℤ) ≠ 0) zero

/-- The neutral functor lemma acts on the actual doubled equality transport. -/
theorem canonical_map_transport {a b : coefficientCategory} (h : a = b) :
    IsEqualityMorphism (doubling.map (eqToHom h)) :=
  isEqualityMorphism_map doubling (isEqualityMorphism_eqToHom h)

/-- The original composition entry point accepts the old Grothendieck witnesses directly. -/
theorem original_comp_accepts_compatibility {C : Type u} [Category.{v} C]
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hf : FullOppositeTransport.EqTransport f) (hg : FullOppositeTransport.EqTransport g) :
    IsEqualityMorphism (f ≫ g) := isEqualityMorphism_comp hf hg

/-- The old chosen-Iso entry point retains its actual full forward arrow. -/
theorem original_iso_hom {C : Type u} [Category.{v} C]
    {a b : C} {E : a ≅ b} (hE : IsEqualityTransport E) :
    FullOppositeTransport.EqTransport E.hom := isEqualityMorphism_hom hE

/-- The same chosen Iso retains its independently supplied inverse direction. -/
theorem original_iso_inv {C : Type u} [Category.{v} C]
    {a b : C} {E : a ≅ b} (hE : IsEqualityTransport E) :
    FullOppositeTransport.EqTransport E.inv := isEqualityMorphism_inv hE

end CategoryTheory.IsEqualityMorphismCompatibility
