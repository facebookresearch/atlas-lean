/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Simultaneous lifts of pairwise square-zero tuples

Over a square-zero ideal, correcting a tuple of representatives amounts to solving one
system of linear equations on a tuple of ideal elements. The system includes both the
square equation at each coordinate and the mixed equation for every pair of coordinates.
-/

@[expose] public section

namespace Ideal.Quotient

variable {A ι : Type*} [CommRing A] {I : Ideal A}

/-- The simultaneous correction equations are precisely the vanishing of the corrected
products, including the diagonal products. -/
theorem pairwise_sq_zero_correction_iff (hI : I ^ 2 = ⊥) (a : ι → A) (t : ι → I) :
    (∀ i j, (a i - (t i : A)) * (a j - (t j : A)) = 0) ↔
      ∀ i j, a i * a j = a i * (t j : A) + a j * (t i : A) := by
  have formula (i j : ι) :
      (a i - (t i : A)) * (a j - (t j : A)) =
        a i * a j - (a i * (t j : A) + a j * (t i : A)) := by
    have hz : (t i : A) * (t j : A) = 0 := Ideal.mem_bot.mp
      (hI ▸ (pow_two I ▸ Ideal.mul_mem_mul (t i).property (t j).property))
    calc
      _ = a i * a j - (a i * (t j : A) + a j * (t i : A)) + (t i : A) * (t j : A) := by ring
      _ = _ := by rw [hz, add_zero]
  simp only [formula, sub_eq_zero]

/-- A solution of the simultaneous correction equations gives the literal lift `a - t`. -/
theorem pairwise_sq_zero_correction (hI : I ^ 2 = ⊥) (a : ι → A) (t : ι → I)
    (h : ∀ i j, a i * a j = a i * (t j : A) + a j * (t i : A)) :
    (∀ i, mk I (a i - (t i : A)) = mk I (a i)) ∧
      ∀ i j, (a i - (t i : A)) * (a j - (t j : A)) = 0 := by
  refine ⟨?_, (pairwise_sq_zero_correction_iff hI a t).mpr h⟩
  intro i
  rw [map_sub, eq_zero_iff_mem.mpr (t i).property, sub_zero]

/-- A tuple of quotient classes has an entrywise representative with all products zero
exactly when a single tuple of elements of the ideal solves all correction equations. -/
theorem exists_pairwise_sq_zero_lift_iff (hI : I ^ 2 = ⊥) (a : ι → A) :
    (∃ b : ι → A, (∀ i, mk I (b i) = mk I (a i)) ∧ ∀ i j, b i * b j = 0) ↔
      ∃ t : ι → I, ∀ i j, a i * a j = a i * (t j : A) + a j * (t i : A) := by
  constructor
  · rintro ⟨b, hb, hzero⟩
    let t (i : ι) : I := ⟨a i - b i, eq_zero_iff_mem.mp (by rw [map_sub, hb i, sub_self])⟩
    refine ⟨t, (pairwise_sq_zero_correction_iff hI a t).mp ?_⟩
    intro i j
    change (a i - (a i - b i)) * (a j - (a j - b j)) = 0
    simpa only [sub_sub_cancel] using hzero i j
  · rintro ⟨t, ht⟩
    exact ⟨fun i ↦ a i - (t i : A), pairwise_sq_zero_correction hI a t ht⟩

/-- The simultaneous criterion for a pairwise square-zero tuple in the actual quotient. -/
theorem exists_pairwise_sq_zero_lift_iff_of_rep (hI : I ^ 2 = ⊥)
    (x : {x : ι → A ⧸ I // ∀ i j, x i * x j = 0}) (a : ι → A) (ha : ∀ i, mk I (a i) = x.1 i) :
    (∃ b : ι → A, (∀ i, mk I (b i) = x.1 i) ∧ ∀ i j, b i * b j = 0) ↔
      ∃ t : ι → I, ∀ i j, a i * a j = a i * (t j : A) + a j * (t i : A) := by
  have hx : x.1 = fun i ↦ mk I (a i) := (funext ha).symm
  rw [hx, exists_pairwise_sq_zero_lift_iff hI]

/-- Solvability of the simultaneous correction equations depends only on the quotient tuple. -/
theorem pairwise_sq_zero_obstruction_iff_of_mk_eq (hI : I ^ 2 = ⊥) {a b : ι → A}
    (hab : ∀ i, mk I (a i) = mk I (b i)) :
    (∃ t : ι → I, ∀ i j, a i * a j = a i * (t j : A) + a j * (t i : A)) ↔
      ∃ t : ι → I, ∀ i j, b i * b j = b i * (t j : A) + b j * (t i : A) := by
  simp only [← exists_pairwise_sq_zero_lift_iff hI, hab]

end Ideal.Quotient
