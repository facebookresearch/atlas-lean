/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct

/-!
# Translation of a square-zero disk annihilator fibre

Fix a generalized element `d` of the disk `D`. On the fibre of disk multiplication by `d`
over zero, the mixed product of the two coordinates vanishes. Translation by the coordinate
of `d` therefore stays in the disk and in the same fibre. Its inverse subtracts that
coordinate. This is a translation for a fixed parameter, not an addition on `D × D`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] {S T : C}

local notation "D" => firstOrderInfinitesimals R

/-- The generalized fibre of native disk multiplication by `d` over zero. -/
abbrev annihilatorFibre (d : T ⟶ D) :=
  {x : T ⟶ D // CartesianMonoidalCategory.lift x d ≫ multiply R = toUnit T ≫ zero R}

/-- The native fibre equation is annihilation of the two coordinates in the ring of
morphisms at the parameter object. -/
theorem annihilatorFibre_condition (x d : T ⟶ D) :
    CartesianMonoidalCategory.lift x d ≫ multiply R = toUnit T ≫ zero R ↔
      (x ≫ ι R) * (d ≫ ι R) = 0 := by
  have h : (CartesianMonoidalCategory.lift x d ≫ multiply R) ≫ ι R =
      (x ≫ ι R) * (d ≫ ι R) := by
    rw [Category.assoc, multiply_ι, MonObj.comp_mul]
    simp
  constructor
  · intro he
    exact h.symm.trans ((congrArg (fun f ↦ f ≫ ι R) he).trans (toUnit_zero_ι R T))
  · intro he
    apply firstOrderInfinitesimals.hom_ext
    exact h.trans (he.trans (toUnit_zero_ι R T).symm)

omit [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] in
private theorem square_add {a b : T ⟶ R} (ha : a * a = 0) (hb : b * b = 0)
    (hab : a * b = 0) : (a + b) * (a + b) = 0 := by
  have hba : b * a = 0 := (mul_comm _ _).trans hab
  simp only [add_mul, mul_add, ha, hb, hab, hba, add_zero]

private def shift {d : T ⟶ D} (x : annihilatorFibre R d) (b : T ⟶ R)
    (hb : b * b = 0) (hxb : (x.val ≫ ι R) * b = 0) (hbd : b * (d ≫ ι R) = 0) :
    annihilatorFibre R d :=
  ⟨firstOrderInfinitesimals.lift (x.val ≫ ι R + b)
      (square_add R (comp_ι_mul_comp_ι R x.val) hb hxb),
    (annihilatorFibre_condition R _ d).2 (by
      rw [lift_ι, add_mul, (annihilatorFibre_condition R x.val d).1 x.property, hbd, add_zero])⟩

private theorem shift_coord {d : T ⟶ D} (x : annihilatorFibre R d) (b : T ⟶ R)
    (hb : b * b = 0) (hxb : (x.val ≫ ι R) * b = 0) (hbd : b * (d ≫ ι R) = 0) :
    (shift R x b hb hxb hbd).val ≫ ι R = x.val ≫ ι R + b := by
  simp only [shift, lift_ι]

/-- Translation by `d` and translation by `-d` are inverse on the native annihilator fibre. -/
def annihilatorTranslate (d : T ⟶ D) : annihilatorFibre R d ≃ annihilatorFibre R d := by
  let b := d ≫ ι R
  have hb : b * b = 0 := comp_ι_mul_comp_ι R d
  let forward (x : annihilatorFibre R d) :=
    shift R x b hb ((annihilatorFibre_condition R x.val d).1 x.property) hb
  let backward (x : annihilatorFibre R d) := shift R x (-b)
    (by rw [neg_mul_neg, hb])
    (by rw [mul_neg, (annihilatorFibre_condition R x.val d).1 x.property, neg_zero])
    (by rw [neg_mul, hb, neg_zero])
  refine ⟨forward, backward, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply firstOrderInfinitesimals.hom_ext
    rw [show (backward (forward x)).val ≫ ι R = (forward x).val ≫ ι R + -b from
      shift_coord R _ _ _ _ _, show (forward x).val ≫ ι R = x.val ≫ ι R + b from
      shift_coord R _ _ _ _ _]
    exact add_neg_cancel_right _ _
  · intro x
    apply Subtype.ext
    apply firstOrderInfinitesimals.hom_ext
    rw [show (forward (backward x)).val ≫ ι R = (backward x).val ≫ ι R + b from
      shift_coord R _ _ _ _ _, show (backward x).val ≫ ι R = x.val ≫ ι R + -b from
      shift_coord R _ _ _ _ _]
    exact neg_add_cancel_right _ _

/-- The forward and inverse coordinates are literally obtained by adding or subtracting
`d` in the generalized-element ring. -/
theorem annihilatorTranslate_coords (d : T ⟶ D) (x : annihilatorFibre R d) :
    (annihilatorTranslate R d x).val ≫ ι R = x.val ≫ ι R + d ≫ ι R ∧
      ((annihilatorTranslate R d).symm x).val ≫ ι R = x.val ≫ ι R + -(d ≫ ι R) := by
  constructor <;> simp only [annihilatorTranslate, shift, Equiv.coe_fn_mk, Equiv.symm_mk, lift_ι]

/-- Restrict a generalized point of the annihilator fibre and its fixed multiplier. -/
def restrictAnnihilator (q : S ⟶ T) {d : T ⟶ D} (x : annihilatorFibre R d) :
    annihilatorFibre R (q ≫ d) :=
  ⟨q ≫ x.val, (annihilatorFibre_condition R _ _).2 (by
    rw [Category.assoc, Category.assoc, ← MonObj.comp_mul,
      (annihilatorFibre_condition R x.val d).1 x.property, AddMonObj.comp_zero])⟩

/-- Translation of the fixed fibre commutes with restriction of both coordinates. -/
theorem restrict_annihilatorTranslate (q : S ⟶ T) (d : T ⟶ D) (x : annihilatorFibre R d) :
    restrictAnnihilator R q (annihilatorTranslate R d x) =
      annihilatorTranslate R (q ≫ d) (restrictAnnihilator R q x) := by
  apply Subtype.ext
  apply firstOrderInfinitesimals.hom_ext
  change (q ≫ (annihilatorTranslate R d x).val) ≫ ι R = _
  rw [Category.assoc, (annihilatorTranslate_coords R d x).1,
    (annihilatorTranslate_coords R (q ≫ d) (restrictAnnihilator R q x)).1,
    AddMonObj.comp_add]
  simp only [restrictAnnihilator, Category.assoc]

end CategoryTheory.firstOrderInfinitesimals
