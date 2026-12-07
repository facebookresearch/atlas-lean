/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! Modulo sixteen, multiplying two order-three points can give a nonzero order-one
point. Multiplying an order-one point by an order-two point always gives zero. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimals
open scoped MonObj RingObj

namespace PrimePowerOrderProductTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 4)
private abbrev D (k : ℕ) := higherInfinitesimals A k
private abbrev coord := @higherInfinitesimals.ι
private abbrev prodMap (k l : ℕ) := orderDiskProduct A k l

private theorem powAt {T : Type} (f : T ⟶ A) (k : ℕ) (t : T) :
    (f ^ (k + 1)) t = (f t) ^ (k + 1) := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ]
    change (f ^ (k + 1)) t * f t = (f t) ^ (k + 1 + 1)
    exact (congrArg (fun a : A ↦ a * f t) ih).trans (pow_succ (f t) (k + 1)).symm

private def point (k : ℕ) (a : A) (h : a ^ (k + 1) = 0) : PUnit ⟶ D k :=
  lift A k (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun t ↦
    (powAt (↾fun _ : PUnit ↦ a) k t).trans h)

private theorem readPoint (k : ℕ) (a : A) (h : a ^ (k + 1) = 0) :
    coord A k (point k a h PUnit.unit) = a :=
  ConcreteCategory.congr_hom (lift_ι A k _ _) PUnit.unit

private def two : D 3 := point 3 2 (by decide) PUnit.unit
private def six : D 3 := point 3 6 (by decide) PUnit.unit
private def ten : D 3 := point 3 10 (by decide) PUnit.unit
private def four : D 1 := point 1 4 (by decide) PUnit.unit
private def twelve : D 2 := point 2 12 (by decide) PUnit.unit

-- Both products are read from separately supplied native disk coordinates.
private theorem readTwelve : prodMap 3 3 (two, six) = 12 := by
  change coord A 3 two * coord A 3 six = (12 : A)
  exact (congrArg₂ (· * ·) (readPoint 3 2 (by decide)) (readPoint 3 6 (by decide))).trans
    (by decide)

private theorem readFour : prodMap 3 3 (two, ten) = 4 := by
  change coord A 3 two * coord A 3 ten = (4 : A)
  exact (congrArg₂ (· * ·) (readPoint 3 2 (by decide)) (readPoint 3 10 (by decide))).trans
    (by decide)

example : prodMap 1 2 (four, twelve) = 0 := by
  change coord A 1 four * coord A 2 twelve = (0 : A)
  exact (congrArg₂ (· * ·) (readPoint 1 4 (by decide)) (readPoint 2 12 (by decide))).trans
    (by decide)

private theorem coordPower (x : D 3) : (coord A 3 x) ^ 4 = 0 := by
  have h := comp_ι_pow A 3 (𝟙 (D 3))
  rw [Category.id_comp] at h
  have he := ConcreteCategory.congr_hom h x
  change ((coord A 3) ^ (3 + 1)) x = (0 : A) at he
  rw [powAt (coord A 3) 3] at he
  exact he

-- Verify the genuine order-one equation on the native product without an image criterion.
private theorem squareProduct : prodMap 3 3 ^ 2 = 0 := by
  let e := ZMod.finEquiv 16
  have even : ∀ i : Fin 16, e i ^ 4 = 0 → e i = 2 * ((i.val / 2 : ℕ) : A) := by decide
  have evenPoint (z : D 3) : ∃ b : A, coord A 3 z = 2 * b := by
    let j := e.symm (coord A 3 z)
    have hj : e j = coord A 3 z := e.apply_symm_apply _
    exact ⟨((j.val / 2 : ℕ) : A), hj.symm.trans (even j (hj.symm ▸ coordPower z))⟩
  apply ConcreteCategory.ext_apply
  intro x
  rw [powAt (prodMap 3 3) 1]
  change (coord A 3 x.1 * coord A 3 x.2) ^ 2 = (0 : A)
  obtain ⟨a, ha⟩ := evenPoint x.1
  obtain ⟨b, hb⟩ := evenPoint x.2
  rw [ha, hb, mul_mul_mul_comm, mul_pow]
  change (4 : A) ^ 2 * (a * b) ^ 2 = 0
  rw [show (4 : A) ^ 2 = 0 by decide, zero_mul]

private def actualLift : (D 3 ⊗ D 3) ⟶ D 1 := lift A 1 (prodMap 3 3) squareProduct

example : coord A 1 (actualLift (two, six)) = 12 ∧ coord A 1 (actualLift (two, ten)) = 4 :=
  ⟨(ConcreteCategory.congr_hom (lift_ι A 1 _ squareProduct)
      ((two, six) : D 3 ⊗ D 3)).trans readTwelve,
    (ConcreteCategory.congr_hom (lift_ι A 1 _ squareProduct)
      ((two, ten) : D 3 ⊗ D 3)).trans readFour⟩

-- The actual order-zero equation would force every product to be zero.
example : ¬ ∃ f : (D 3 ⊗ D 3) ⟶ D 0, f ≫ coord A 0 = prodMap 3 3 := by
  rintro ⟨f, hf⟩
  have h := comp_ι_pow A 0 f
  rw [Nat.zero_add, pow_one, hf] at h
  have he := ConcreteCategory.congr_hom h ((two, six) : D 3 ⊗ D 3)
  exact (by decide : (12 : A) ≠ 0) (readTwelve.symm.trans he)

example : Set.range (prodMap 3 3) = (Ideal.span {(4 : A)} : Set A) :=
  range_orderDiskProduct_primePower (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two (by decide) 3 3

example : Set.range (prodMap 1 2) = {0} :=
  (range_orderDiskProduct_eq_zero_iff (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) 1 2).mpr (by decide)

example : ∃ f : (D 1 ⊗ D 2) ⟶ D 0, f ≫ coord A 0 = prodMap 1 2 :=
  (orderDiskProduct_factors_iff_primePower (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) 1 2 0).mpr (by decide)

private theorem nativePower (k : ℕ) (x : D k) : (coord A k x) ^ (k + 1) = 0 := by
  have h := comp_ι_pow A k (𝟙 (D k))
  rw [Category.id_comp] at h
  have he := ConcreteCategory.congr_hom h x
  change ((coord A k) ^ (k + 1)) x = (0 : A) at he
  rw [powAt (coord A k) k] at he
  exact he

-- Both equations force a factor of four, so the actual product vanishes.
private theorem saturatedProduct : prodMap 1 2 = 0 := by
  let e := ZMod.finEquiv 16
  have square : ∀ i : Fin 16, e i ^ 2 = 0 → e i = 4 * ((i.val / 4 : ℕ) : A) := by decide
  have cube : ∀ i : Fin 16, e i ^ 3 = 0 → e i = 4 * ((i.val / 4 : ℕ) : A) := by decide
  apply ConcreteCategory.ext_apply
  intro x
  change coord A 1 x.1 * coord A 2 x.2 = (0 : A)
  let i := e.symm (coord A 1 x.1)
  let j := e.symm (coord A 2 x.2)
  have hi : e i = coord A 1 x.1 := e.apply_symm_apply _
  have hj : e j = coord A 2 x.2 := e.apply_symm_apply _
  rw [← hi, ← hj, square i (hi.symm ▸ nativePower 1 x.1), cube j (hj.symm ▸ nativePower 2 x.2),
    mul_mul_mul_comm, show (4 : A) * 4 = 0 by decide, zero_mul]

private theorem saturatedEquation : prodMap 1 2 ^ (0 + 1) = 0 := by
  simpa only [Nat.zero_add, pow_one] using saturatedProduct

private def saturatedLift : (D 1 ⊗ D 2) ⟶ D 0 :=
  lift A 0 (prodMap 1 2) saturatedEquation

example : saturatedLift ≫ coord A 0 = prodMap 1 2 := lift_ι A 0 _ saturatedEquation

example : coord A 0 (saturatedLift (point 1 4 (by decide) PUnit.unit,
    point 2 12 (by decide) PUnit.unit)) = 0 := by
  let x := point 1 4 (by decide) PUnit.unit
  let y := point 2 12 (by decide) PUnit.unit
  change coord A 0 (saturatedLift (x, y)) = _
  have h := ConcreteCategory.congr_hom (lift_ι A 0 _ saturatedEquation) ((x, y) : D 1 ⊗ D 2)
  change coord A 0 (saturatedLift (x, y)) = coord A 1 x * coord A 2 y at h
  rw [h, show coord A 1 x = 4 from readPoint 1 4 _, show coord A 2 y = 12 from readPoint 2 12 _]
  decide

end PrimePowerOrderProductTest
