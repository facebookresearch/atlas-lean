/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleLeastOrder
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Least order modulo thirty-two

The coordinates `4` and `8` have unequal valuations. Every word of length three
vanishes, but the square of the first coordinate does not. Empty and zero tuples
already have order zero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped MonObj RingObj

namespace PrimePowerTupleLeastOrderTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 5)
private abbrev Disk (k : ℕ) := higherInfinitesimalsTuple A k 2
private def marker : Fin 2 → A := ![4, 8]

private theorem productAt {T : Type} (k : ℕ) (f : Fin (k + 1) → (T ⟶ A)) (t : T) :
    (∏ i, f i) t = ∏ i, f i t := by
  induction k with
  | zero => rw [Fin.prod_univ_one, Fin.prod_univ_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ f, Fin.prod_univ_succ (fun j ↦ f j t)]
    change f 0 t * (∏ j : Fin (k + 1), f j.succ) t = _
    rw [ih]

private theorem words : ∀ w : Fin 3 → Fin 2, (∏ j, marker (w j)) = 0 := by decide
private def point : PUnit ⟶ Disk 2 :=
  lift A 2 2 (fun i ↦ ↾fun _ ↦ marker i) (fun w ↦ ConcreteCategory.ext_apply fun t ↦ by
    rw [productAt]
    exact words w)

private theorem point_coord (i : Fin 2) : coord A 2 2 i (point PUnit.unit) = marker i :=
  ConcreteCategory.congr_hom (lift_coord A 2 2 _ _ i) PUnit.unit

/-- Read the actual tuple and its mixed word on the minimal-order lift. -/
example : coord A 2 2 0 (point PUnit.unit) = 4 ∧ coord A 2 2 1 (point PUnit.unit) = 8 ∧
    (∏ j, coord A 2 2 ((![0, 1, 0] : Fin 3 → Fin 2) j) (point PUnit.unit)) = 0 := by
  simp only [point_coord]
  decide

/-- The repeated first-coordinate word of length two excludes that same tuple at order one. -/
example : ¬ ∃ x : Disk 1, ∀ i, coord A 1 2 i x = marker i := by
  rintro ⟨z, hz⟩
  let w : Fin 2 → Fin 2 := fun _ ↦ 0
  have h := prod_coord A 1 2 (𝟙 (Disk 1)) w
  simp only [Category.id_comp] at h
  have hv : (∏ j, coord A 1 2 (w j) z) = (0 : A) := by
    rw [← productAt]
    exact ConcreteCategory.congr_hom h z
  simp_rw [hz] at hv
  exact (by decide : (∏ j, marker (w j)) ≠ 0) hv

example : commonPrimePowerThreshold marker = 2 := by decide

example : IsLeast {k : ℕ | ∃ x : Disk k, ∀ i, coord A k 2 i x = marker i} 2 := by
  have h := least_coord_primePower_order (p := 2) (n := 5)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two marker
  have ht : commonPrimePowerThreshold marker = 2 := by decide
  have hc : (5 : ℕ) ⌈/⌉ 2 - 1 = 2 := by decide
  simpa only [ht, ite_eq_right (by decide : (5 : ℕ) ≠ 0),
    ite_eq_right (by decide : (2 : ℕ) ≠ 0), hc] using h

private def emptyAtZero : PUnit ⟶ higherInfinitesimalsTuple A 0 0 :=
  lift A 0 0 (fun i ↦ i.elim0) (fun w ↦ (w 0).elim0)

example : (∃ x : higherInfinitesimalsTuple A 0 0, ∀ i : Fin 0, coord A 0 0 i x = i.elim0) ∧
    commonPrimePowerThreshold (fun i : Fin 0 ↦ (i.elim0 : A)) = 5 := by
  exact ⟨⟨emptyAtZero PUnit.unit, fun i ↦ i.elim0⟩,
    (commonPrimePowerThreshold_eq_top_iff Nat.prime_two _).mpr fun i ↦ i.elim0⟩

private def zeroAtZero : PUnit ⟶ Disk 0 :=
  lift A 0 2 (fun _ ↦ ↾fun _ ↦ 0) (fun w ↦ ConcreteCategory.ext_apply fun t ↦ by
    rw [productAt, Fin.prod_univ_one]
    rfl)

example : coord A 0 2 1 (zeroAtZero PUnit.unit) = 0 :=
  ConcreteCategory.congr_hom (lift_coord A 0 2 _ _ 1) PUnit.unit

private def unitTuple : Fin 2 → A := ![1, 8]

/-- In every order, the word repeating the first coordinate of `(1,8)` evaluates to one. -/
example (k : ℕ) : ¬ ∃ z : Disk k, ∀ i, coord A k 2 i z = unitTuple i := by
  rintro ⟨z, hz⟩
  let w : Fin (k + 1) → Fin 2 := fun _ ↦ 0
  have h := prod_coord A k 2 (𝟙 (Disk k)) w
  simp only [Category.id_comp] at h
  have hword : (∏ j, coord A k 2 (w j) z) = (0 : A) := by
    rw [← productAt]
    exact ConcreteCategory.congr_hom h z
  have hone : ∀ j : Fin (k + 1), coord A k 2 (w j) z = (1 : A) := fun j ↦ hz (w j)
  simp only [hone, Finset.prod_const_one] at hword
  exact (by decide : (1 : A) ≠ 0) hword

example : {k : ℕ | ∃ x : Disk k, ∀ i, coord A k 2 i x = unitTuple i} = ∅ := by
  have ht : commonPrimePowerThreshold unitTuple = 0 :=
    (commonPrimePowerThreshold_eq_zero_iff Nat.prime_two (by decide) _).mpr
      ⟨0, by change IsUnit (1 : A); exact isUnit_one⟩
  simpa only [ht, ite_eq_right (by decide : (5 : ℕ) ≠ 0), ite_eq_left rfl, ite_true] using
    least_coord_primePower_order (p := 2) (n := 5)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two unitTuple

private abbrev A₁ := ZMod 1

private def trivialAtZero : PUnit ⟶ higherInfinitesimalsTuple A₁ 0 1 :=
  lift A₁ 0 1 (fun _ ↦ ↾fun _ ↦ 1) (fun _ ↦
    ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _)

/-- Modulo one, even the unit residue agrees with zero in the actual order-zero disk. -/
example : coord A₁ 0 1 0 (trivialAtZero PUnit.unit) = 1 ∧ (1 : A₁) = 0 :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end PrimePowerTupleLeastOrderTests
