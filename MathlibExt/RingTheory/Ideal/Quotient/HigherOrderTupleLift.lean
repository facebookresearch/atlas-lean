/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simultaneous lifts of tuples with vanishing words

Through a square-zero ideal, the change in a word product is a sum of single-position
replacements. One correction tuple must solve the equations for every word. A label
that occurs more than once contributes once at each of its positions.
-/

@[expose] public section

open scoped BigOperators

namespace Ideal.Quotient

variable {A ι J : Type*} [CommRing A] {I : Ideal A}

private theorem mul_prod_sub_of_mem (hI : I ^ 2 = ⊥) (c : I)
    (s : Finset J) (a : J → A) (t : J → I) :
    (c : A) * (∏ j ∈ s, (a j - (t j : A))) = (c : A) * ∏ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hz : (c : A) * (t j : A) = 0 := Ideal.mem_bot.mp
      (hI ▸ (pow_two I ▸ Ideal.mul_mem_mul c.property (t j).property))
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    calc
      _ = a j * ((c : A) * ∏ l ∈ s, (a l - (t l : A))) := by
        rw [← mul_assoc (c : A), mul_sub, hz, sub_zero, mul_comm (c : A) (a j), mul_assoc]
      _ = _ := by rw [ih, mul_left_comm]

private theorem prod_sub_single_replacements [LinearOrder J] (hI : I ^ 2 = ⊥)
    (s : Finset J) (a : J → A) (t : J → I) :
    (∏ j ∈ s, (a j - (t j : A))) = (∏ j ∈ s, a j) -
      ∑ j ∈ s, (t j : A) * ∏ l ∈ s.erase j, a l := by
  classical
  rw [Finset.prod_sub_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hdis : Disjoint (s.filter (· < j)) (s.filter (j < ·)) := by
    refine Finset.disjoint_left.mpr fun l hl hr ↦ ?_
    exact (Finset.mem_filter.mp hl).2.not_gt (Finset.mem_filter.mp hr).2
  have hunion : s.filter (· < j) ∪ s.filter (j < ·) = s.erase j := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hl, hlt⟩ | ⟨hl, hgt⟩)
      · exact ⟨hlt.ne, hl⟩
      · exact ⟨hgt.ne.symm, hl⟩
    · rintro ⟨hne, hl⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hl, hlt⟩
      · exact Or.inr ⟨hl, hgt⟩
  rw [mul_prod_sub_of_mem hI (t j) (s.filter (· < j)) a t, mul_assoc,
    ← Finset.prod_union hdis, hunion]

/-- The first-order change in a word product, summed over its positions rather than labels. -/
def wordCorrection {n : ℕ} (a : ι → A) (t : ι → I) (w : Fin n → ι) : A :=
  ∑ j, (t (w j) : A) * ∏ l ∈ Finset.univ.erase j, a (w l)

/-- Subtracting ideal corrections subtracts exactly the sum of single-position replacements
from a word product when the ideal has square zero. -/
theorem prod_sub_eq_sub_wordCorrection {n : ℕ} (hI : I ^ 2 = ⊥)
    (a : ι → A) (t : ι → I) (w : Fin n → ι) :
    (∏ j, (a (w j) - (t (w j) : A))) = (∏ j, a (w j)) - wordCorrection a t w :=
  prod_sub_single_replacements hI Finset.univ (fun j ↦ a (w j)) (fun j ↦ t (w j))

/-- The product of representatives of a vanishing quotient word lies in the quotient ideal. -/
theorem wordProduct_mem_of_quotient_zero {n : ℕ} (a : ι → A) (w : Fin n → ι)
    (hz : (∏ j, mk I (a (w j))) = 0) : (∏ j, a (w j)) ∈ I :=
  eq_zero_iff_mem.mp (by simpa only [map_prod] using hz)

/-- A solution of every word equation gives the literal corrected tuple `a − t`, with
unchanged quotient coordinates and all words of length `k + 1` zero. -/
theorem word_zero_lift_of_correction (k : ℕ) (hI : I ^ 2 = ⊥) (a : ι → A) (t : ι → I)
    (ht : ∀ w : Fin (k + 1) → ι, (∏ j, a (w j)) = wordCorrection a t w) :
    (∀ i, mk I (a i - (t i : A)) = mk I (a i)) ∧
      ∀ w : Fin (k + 1) → ι, (∏ j, (a (w j) - (t (w j) : A))) = 0 := by
  constructor
  · intro i
    rw [map_sub, eq_zero_iff_mem.mpr (t i).property, sub_zero]
  · intro w
    rw [prod_sub_eq_sub_wordCorrection hI, ht w, sub_self]

/-- A quotient tuple has a simultaneous lift with all words of length `k + 1` zero if and
only if one tuple of ideal corrections satisfies every word equation for its representatives. -/
theorem exists_word_zero_lift_iff (k : ℕ) (hI : I ^ 2 = ⊥) (q : ι → A ⧸ I)
    (a : ι → A) (ha : ∀ i, mk I (a i) = q i) :
    (∃ b : ι → A, (∀ i, mk I (b i) = q i) ∧ ∀ w : Fin (k + 1) → ι, (∏ j, b (w j)) = 0) ↔
      ∃ t : ι → I, ∀ w : Fin (k + 1) → ι, (∏ j, a (w j)) = wordCorrection a t w := by
  constructor
  · rintro ⟨b, hb, hz⟩
    let t (i : ι) : I := ⟨a i - b i, eq_zero_iff_mem.mp (by rw [map_sub, ha i, hb i, sub_self])⟩
    refine ⟨t, fun w ↦ sub_eq_zero.mp ?_⟩
    rw [← prod_sub_eq_sub_wordCorrection hI]
    change (∏ j, (a (w j) - (a (w j) - b (w j)))) = 0
    simpa only [sub_sub_cancel] using hz w
  · rintro ⟨t, ht⟩
    have h := word_zero_lift_of_correction k hI a t ht
    exact ⟨fun i ↦ a i - (t i : A), fun i ↦ (h.1 i).trans (ha i), h.2⟩

end Ideal.Quotient
