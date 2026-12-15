/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Cyclic rotations of noncommutative products

Splitting a word at its rotation point writes its product as a prefix
product followed by a suffix product. The rotated product reverses these
two blocks and is conjugated by the inverse of the prefix product. It need
not be equal to the original product, but the exponents giving the identity
and the multiplicative order are unchanged.
-/

public section

namespace List

variable {G : Type*} [Group G]

/-- Rotation conjugates the ordered product by the inverse of the prefix product.
The prefix length is taken modulo the length of the word. -/
theorem prod_rotate_eq_prefix_conj (word : List G) (k : ℕ) :
    (word.rotate k).prod = (word.take (k % word.length)).prod⁻¹ * word.prod *
      (word.take (k % word.length)).prod := by
  cases word with
  | nil => simp
  | cons a word =>
    let n := k % (a :: word).length
    let pre := ((a :: word).take n).prod
    let post := ((a :: word).drop n).prod
    have within : n ≤ (a :: word).length := Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
    change ((a :: word).rotate k).prod = pre⁻¹ * (a :: word).prod * pre
    have product : (a :: word).prod = pre * post := by
      change (a :: word).prod = ((a :: word).take n).prod * ((a :: word).drop n).prod
      rw [← List.prod_append, List.take_append_drop]
    have rotated : ((a :: word).rotate k).prod = post * pre := by
      rw [← List.rotate_mod (a :: word) k, List.rotate_eq_drop_append_take within,
        List.prod_append]
    rw [rotated, product, ← mul_assoc pre⁻¹ pre post, inv_mul_cancel, one_mul]

/-- The product of a rotated group word is conjugate to that of the original. -/
theorem isConj_prod_rotate (word : List G) (k : ℕ) :
    IsConj word.prod (word.rotate k).prod := by
  refine isConj_iff.mpr ⟨(word.take (k % word.length)).prod⁻¹, ?_⟩
  rw [inv_inv]
  exact (prod_rotate_eq_prefix_conj word k).symm

private theorem conj_eq_one {a b : G} (h : IsConj a b) (ha : a = 1) : b = 1 := by
  obtain ⟨c, eq⟩ := isConj_iff.mp h
  rw [ha, mul_one, mul_inv_cancel] at eq
  exact eq.symm

/-- A power of the ordered product is one exactly when the same power of the
rotated product is one. -/
theorem prod_rotate_pow_eq_one_iff (word : List G) (k n : ℕ) :
    (word.rotate k).prod ^ n = 1 ↔ word.prod ^ n = 1 := by
  have h := (isConj_prod_rotate word k).pow n
  exact ⟨conj_eq_one h.symm, conj_eq_one h⟩

/-- Multiplicative order is independent of the chosen starting point of the word. -/
theorem orderOf_prod_rotate (word : List G) (k : ℕ) :
    orderOf (word.rotate k).prod = orderOf word.prod := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((prod_rotate_pow_eq_one_iff word k _).mpr
      (orderOf_dvd_iff_pow_eq_one.mp (dvd_refl _)))
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((prod_rotate_pow_eq_one_iff word k _).mp
      (orderOf_dvd_iff_pow_eq_one.mp (dvd_refl _)))

end List
