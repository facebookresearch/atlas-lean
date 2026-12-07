/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerIndexedOrderProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! Three orders in modulus 256, with a separate saturated product of nonzero inputs. -/

noncomputable section

open CategoryTheory Limits higherInfinitesimals
open scoped MonObj RingObj

namespace PrimePowerIndexedOrderProductTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 8)
private abbrev D (k : ℕ) := higherInfinitesimals A k
private abbrev Q (k : Fin 3 → ℕ) := ∏ᶜ fun i ↦ D (k i)
private abbrev coord := @higherInfinitesimals.ι
private abbrev product (k : Fin 3 → ℕ) := indexedOrderDiskProduct 2 8 k
private abbrev leg (k : Fin 3 → ℕ) (i : Fin 3) := Pi.π (fun j ↦ D (k j)) i

private theorem powAt {T : Type} (f : T ⟶ A) (k : ℕ) (t : T) :
    (f ^ (k + 1)) t = (f t) ^ (k + 1) := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ]
    change (f ^ (k + 1)) t * f t = (f t) ^ (k + 1 + 1)
    exact (congrArg (fun a : A ↦ a * f t) ih).trans (pow_succ (f t) (k + 1)).symm

private theorem nativePower (k : ℕ) (x : D k) : (coord A k x) ^ (k + 1) = 0 := by
  have h := comp_ι_pow A k (𝟙 (D k))
  rw [Category.id_comp] at h
  have he := ConcreteCategory.congr_hom h x
  change ((coord A k) ^ (k + 1)) x = (0 : A) at he
  rw [powAt] at he
  exact he

private def pack (k : Fin 3 → ℕ) (a : Fin 3 → A) (h : ∀ i, a i ^ (k i + 1) = 0) :
    PUnit ⟶ Q k := Pi.lift fun i ↦ lift A (k i) (↾fun _ ↦ a i)
      (ConcreteCategory.ext_apply fun t ↦ (powAt (↾fun _ : PUnit ↦ a i) (k i) t).trans (h i))

private theorem packCoord (k : Fin 3 → ℕ) (a : Fin 3 → A) (h : ∀ i, a i ^ (k i + 1) = 0)
    (i : Fin 3) : coord A (k i) (leg k i (pack k a h PUnit.unit)) = a i := by
  unfold pack
  rw [Types.pi_lift_π_apply]
  exact ConcreteCategory.congr_hom (lift_ι A (k i) _ _) PUnit.unit

private theorem productMultiples (k : Fin 3 → ℕ) (x : Q k) :
    ∃ b : A, product k x = (∏ i, (2 : A) ^ (8 ⌈/⌉ (k i + 1))) * b := by
  have h (i : Fin 3) : (2 : A) ^ (8 ⌈/⌉ (k i + 1)) ∣ coord A (k i) (leg k i x) :=
    (zmod_primePow_pow_eq_zero_iff_dvd Nat.prime_two (by decide) (Nat.succ_pos (k i)) _).mp
      (nativePower (k i) (leg k i x))
  choose b hb using h
  refine ⟨∏ i, b i, ?_⟩
  change (∏ i, coord A (k i) (leg k i x)) = (∏ i, (2 : A) ^ (8 ⌈/⌉ (k i + 1))) * ∏ i, b i
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ ↦ hb i)

private abbrev orders : Fin 3 → ℕ := ![3, 4, 7]
private abbrev values : Fin 3 → A := ![4, 12, 6]
private theorem valuesPower : ∀ i, values i ^ (orders i + 1) = 0 := by decide
private abbrev input := pack orders values valuesPower PUnit.unit

private theorem productSquare : product orders ^ 2 = 0 := by
  apply ConcreteCategory.ext_apply
  intro x
  rw [powAt (product orders) 1]
  obtain ⟨b, hb⟩ := productMultiples orders x
  rw [hb, mul_pow]
  change (∏ i, (2 : A) ^ (8 ⌈/⌉ (orders i + 1))) ^ 2 * b ^ 2 = 0
  rw [show (∏ i, (2 : A) ^ (8 ⌈/⌉ (orders i + 1))) ^ 2 = 0 by decide, zero_mul]

private def actualLift : Q orders ⟶ D 1 := lift A 1 (product orders) productSquare

-- The literal order-one lift reads the product of the three independent input coordinates.
example : coord A 1 (actualLift input) = 32 := by
  have h := ConcreteCategory.congr_hom (lift_ι A 1 _ productSquare) input
  change coord A 1 (actualLift input) = (∏ i, coord A (orders i) (leg orders i input)) at h
  rw [h, Fin.prod_univ_three, packCoord, packCoord, packCoord]
  decide

example : ¬ ∃ f : Q orders ⟶ D 0, f ≫ coord A 0 = product orders := by
  rintro ⟨f, hf⟩
  have h := comp_ι_pow A 0 f
  rw [Nat.zero_add, pow_one, hf] at h
  have he := ConcreteCategory.congr_hom h input
  change (∏ i, coord A (orders i) (leg orders i input)) = (0 : A) at he
  rw [Fin.prod_univ_three, packCoord, packCoord, packCoord] at he
  exact (by decide : values 0 * values 1 * values 2 ≠ 0) he

private abbrev saturatedOrders : Fin 3 → ℕ := ![1, 2, 3]
private abbrev saturatedValues : Fin 3 → A := ![16, 24, 12]
private theorem saturatedPower : ∀ i, saturatedValues i ^ (saturatedOrders i + 1) = 0 := by decide
private abbrev saturatedInput := pack saturatedOrders saturatedValues saturatedPower PUnit.unit

private theorem saturatedEquation : product saturatedOrders ^ (0 + 1) = 0 := by
  rw [Nat.zero_add, pow_one]
  apply ConcreteCategory.ext_apply
  intro x
  obtain ⟨b, hb⟩ := productMultiples saturatedOrders x
  rw [hb]
  change (∏ i, (2 : A) ^ (8 ⌈/⌉ (saturatedOrders i + 1))) * b = 0
  rw [show (∏ i, (2 : A) ^ (8 ⌈/⌉ (saturatedOrders i + 1))) = 0 by decide, zero_mul]

private def saturatedLift : Q saturatedOrders ⟶ D 0 :=
  lift A 0 (product saturatedOrders) saturatedEquation

-- All three inputs are nonzero, but the native multiplication lands in order zero.
example : (∀ i, coord A (saturatedOrders i) (leg saturatedOrders i saturatedInput) ≠ 0) ∧
    coord A 0 (saturatedLift saturatedInput) = 0 := by
  constructor
  · intro i
    rw [packCoord]
    exact (by decide : ∀ i, saturatedValues i ≠ 0) i
  · have h := ConcreteCategory.congr_hom (lift_ι A 0 _ saturatedEquation) saturatedInput
    change coord A 0 (saturatedLift saturatedInput) =
      (∏ i, coord A (saturatedOrders i) (leg saturatedOrders i saturatedInput)) at h
    rw [h, Fin.prod_univ_three, packCoord, packCoord, packCoord]
    decide

example : Set.range (product orders) = (Ideal.span {(32 : A)} : Set A) :=
  range_indexedOrderDiskProduct_primePower (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) orders

example : ∃ f : Q saturatedOrders ⟶ D 0, f ≫ coord A 0 = product saturatedOrders :=
  (indexedOrderDiskProduct_factors_iff_primePower (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) saturatedOrders 0).mpr (by decide)

end PrimePowerIndexedOrderProductTest
