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
# Lifting square-zero elements through a square-zero ideal

If `I² = 0`, the square of a representative `a` changes by `2a t` on adding `t ∈ I`.
Consequently a square-zero quotient element has a square-zero lift exactly when the square of
any representative belongs to the image of multiplication by `2a` on `I`. A preimage `t`
gives the corrected representative `a - t`.
-/

@[expose] public section

namespace Ideal.Quotient

variable {A : Type*} [CommRing A] {I : Ideal A}

/-- The square of a representative after adding an element of a square-zero ideal. -/
theorem sq_add_of_mem_of_ideal_sq_eq_bot (hI : I ^ 2 = ⊥) (a : A) {t : A} (ht : t ∈ I) :
    (a + t) ^ 2 = a ^ 2 + (2 * a) * t := by
  have ht2 : t ^ 2 ∈ I ^ 2 := by
    simpa only [pow_two] using Ideal.mul_mem_mul ht ht
  have hz : t ^ 2 = 0 := Ideal.mem_bot.mp (hI ▸ ht2)
  calc
    (a + t) ^ 2 = a ^ 2 + (2 * a) * t + t ^ 2 := by ring
    _ = _ := by rw [hz, add_zero]

/-- If `t ∈ I` has image `a²` under multiplication by `2a`, then `a - t` is a square-zero
representative of the same quotient element. -/
theorem sq_zero_correction (hI : I ^ 2 = ⊥) (a : A) (t : I) (ht : (2 * a) * (t : A) = a ^ 2) :
    mk I (a - (t : A)) = mk I a ∧ (a - (t : A)) ^ 2 = 0 := by
  constructor
  · rw [map_sub, eq_zero_iff_mem.mpr t.property, sub_zero]
  · rw [sub_eq_add_neg, sq_add_of_mem_of_ideal_sq_eq_bot hI a (I.neg_mem t.property), mul_neg, ht,
      add_neg_cancel]

/-- A quotient class admits a square-zero representative exactly when the square of a given
representative is in the image of multiplication by `2a` on the square-zero ideal. -/
theorem exists_sq_zero_lift_iff (hI : I ^ 2 = ⊥) (a : A) :
    (∃ b : A, mk I b = mk I a ∧ b ^ 2 = 0) ↔
      a ^ 2 ∈ Set.range (fun t : I ↦ (2 * a) * (t : A)) := by
  constructor
  · rintro ⟨b, hb, hb2⟩
    have ht : b - a ∈ I := eq_zero_iff_mem.mp (by rw [map_sub, hb, sub_self])
    have he := sq_add_of_mem_of_ideal_sq_eq_bot hI a ht
    rw [show a + (b - a) = b by abel, hb2] at he
    refine ⟨⟨-(b - a), I.neg_mem ht⟩, ?_⟩
    change (2 * a) * -(b - a) = a ^ 2
    rw [mul_neg]
    exact (eq_neg_of_add_eq_zero_left he.symm).symm
  · rintro ⟨t, ht⟩
    exact ⟨a - (t : A), sq_zero_correction hI a t ht⟩

/-- The criterion for an actual square-zero element of the quotient, using any representative. -/
theorem exists_sq_zero_lift_iff_of_rep (hI : I ^ 2 = ⊥) (x : {x : A ⧸ I // x ^ 2 = 0})
    (a : A) (ha : mk I a = x.1) : (∃ b : A, mk I b = x.1 ∧ b ^ 2 = 0) ↔
      a ^ 2 ∈ Set.range (fun t : I ↦ (2 * a) * (t : A)) := by
  rw [← ha, exists_sq_zero_lift_iff hI]

/-- Vanishing of the obstruction is independent of the representative of the quotient class. -/
theorem sq_zero_obstruction_iff_of_mk_eq (hI : I ^ 2 = ⊥) {a b : A} (hab : mk I a = mk I b) :
    a ^ 2 ∈ Set.range (fun t : I ↦ (2 * a) * (t : A)) ↔
      b ^ 2 ∈ Set.range (fun t : I ↦ (2 * b) * (t : A)) := by
  rw [← exists_sq_zero_lift_iff hI a, ← exists_sq_zero_lift_iff hI b, hab]

end Ideal.Quotient
