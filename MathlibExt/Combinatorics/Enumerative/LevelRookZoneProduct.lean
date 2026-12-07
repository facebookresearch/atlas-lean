/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Zone products of Ferrers boards

Appending a column either continues the last zone or starts a new zone.
The prefix identities separate the last corrected factor from the product.
These are algebraic ingredients of the m-level rook factorization.

Source: Barrese, Loehr, Remmel and Sagan, *m-Level rook placements*, Theorem 2.1.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- The sum of the partial-column heights in level `l`. -/
def levelRookZoneRemainder (m : ℕ) (b : List ℕ) (l : ℕ) : ℤ :=
  ∑ i ∈ range b.length, if b.getD i 0 / m = l then ((b.getD i 0 % m : ℕ) : ℤ) else 0

/-- A factor in the zone-corrected m-level rook product. -/
def levelRookZoneFactor (m : ℕ) (b : List ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  x + (b.getD i 0 / m * m : ℕ) - m * i +
    if i + 1 = b.length ∨ b.getD (i + 1) 0 / m ≠ b.getD i 0 / m then
      levelRookZoneRemainder m b (b.getD i 0 / m) else 0

/-- The zone-corrected product over all columns. -/
def levelRookZoneProduct (m : ℕ) (b : List ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ range b.length, levelRookZoneFactor m b x i

/-- The zone-corrected product with the last column omitted. -/
def levelRookZonePrefix (m : ℕ) (b : List ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ range (b.length - 1), levelRookZoneFactor m b x i

/-- Appending one column adds its remainder exactly to its own zone. -/
theorem levelRookZoneRemainder_append (m : ℕ) (b : List ℕ) (h l : ℕ) :
    levelRookZoneRemainder m (b ++ [h]) l = levelRookZoneRemainder m b l +
      if h / m = l then ((h % m : ℕ) : ℤ) else 0 := by
  unfold levelRookZoneRemainder
  simp only [List.length_append, List.length_singleton, sum_range_succ]
  have he : (b ++ [h]).getD b.length 0 = h := by
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  rw [he]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [List.getD_append _ _ _ _ (mem_range.mp hi)]

/-- The complete product is its prefix times its last factor. -/
theorem levelRookZoneProduct_eq_prefix (m : ℕ) (b : List ℕ) (x : ℤ)
    (hb : 0 < b.length) :
    levelRookZoneProduct m b x = levelRookZonePrefix m b x *
      levelRookZoneFactor m b x (b.length - 1) := by
  have hh := prod_range_succ (fun i => levelRookZoneFactor m b x i) (b.length - 1)
  simpa only [show b.length - 1 + 1 = b.length by omega,
    levelRookZoneProduct, levelRookZonePrefix] using hh

/-- In a weakly increasing board, the height at column `i` is at most the height at column
`j` whenever `i ≤ j < b.length`. -/
theorem ferrersColumnHeight_mono {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < b.length) : b.getD i 0 ≤ b.getD j 0 := by
  have hi := hij.trans_lt hj
  rw [b.getD_eq_getElem _ hi, b.getD_eq_getElem _ hj]
  exact hb.rel_get_of_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij

private theorem earlier_factor_append (m : ℕ) (b : List ℕ) (h : ℕ) (x : ℤ)
    (hb : b.Pairwise (· ≤ ·)) (hfloor : b.getD (b.length - 1) 0 / m ≤ h / m)
    (i : ℕ) (hi : i + 1 < b.length) :
    levelRookZoneFactor m (b ++ [h]) x i = levelRookZoneFactor m b x i := by
  have hget : (b ++ [h]).getD i 0 = b.getD i 0 := List.getD_append _ _ _ _ (by omega)
  have hnext : (b ++ [h]).getD (i + 1) 0 = b.getD (i + 1) 0 :=
    List.getD_append _ _ _ _ hi
  unfold levelRookZoneFactor
  rw [hget, hnext]
  simp only [List.length_append, List.length_singleton,
    show ¬i + 1 = b.length by omega, show ¬i + 1 = b.length + 1 by omega, false_or]
  by_cases hend : b.getD (i + 1) 0 / m ≠ b.getD i 0 / m
  · have hlo : b.getD i 0 / m < h / m := by
      have h1 := Nat.div_le_div_right (c := m) (ferrersColumnHeight_mono hb (i := i) (j := i + 1)
        (by omega) hi)
      have h2 := Nat.div_le_div_right (c := m) (ferrersColumnHeight_mono hb (i := i + 1)
        (j := b.length - 1) (by omega) (by omega))
      omega
    simp only [ite_eq_left hend]
    rw [levelRookZoneRemainder_append]
    rw [ite_eq_right hlo.ne', add_zero]
  · simp only [ite_eq_right hend]

/-- Continuing the last zone adds the old last column's uncorrected factor
to the prefix. -/
theorem levelRookZonePrefix_append_same (m : ℕ) (b : List ℕ) (h : ℕ) (x : ℤ)
    (hb : b.Pairwise (· ≤ ·)) (hb0 : 0 < b.length)
    (hfloor : h / m = b.getD (b.length - 1) 0 / m) :
    levelRookZonePrefix m (b ++ [h]) x = levelRookZonePrefix m b x *
      (x + (b.getD (b.length - 1) 0 / m * m : ℕ) - m * ((b.length - 1 : ℕ) : ℤ)) := by
  change (∏ i ∈ range ((b ++ [h]).length - 1), levelRookZoneFactor m (b ++ [h]) x i) = _
  rw [show (b ++ [h]).length - 1 = b.length by simp]
  have hh := prod_range_succ (fun i => levelRookZoneFactor m (b ++ [h]) x i) (b.length - 1)
  rw [show b.length - 1 + 1 = b.length by omega] at hh
  rw [hh]
  have hp : (∏ i ∈ range (b.length - 1), levelRookZoneFactor m (b ++ [h]) x i) =
      levelRookZonePrefix m b x := by
    apply prod_congr rfl
    intro i hi
    exact earlier_factor_append m b h x hb hfloor.symm.le i (by have hh := mem_range.mp hi; omega)
  rw [hp]
  congr 1
  have hget : (b ++ [h]).getD (b.length - 1) 0 = b.getD (b.length - 1) 0 :=
    List.getD_append _ _ _ _ (by omega)
  have hn : (b ++ [h]).getD b.length 0 = h := by
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  simp only [levelRookZoneFactor, hget, List.length_append, List.length_singleton,
    show b.length - 1 + 1 = b.length by omega, hn, hfloor, ne_eq, not_true_eq_false,
    show ¬b.length = b.length + 1 by omega, or_self, ite_false, add_zero]

/-- Starting a new zone leaves the old complete product as the new prefix. -/
theorem levelRookZonePrefix_append_lt (m : ℕ) (b : List ℕ) (h : ℕ) (x : ℤ)
    (hb : b.Pairwise (· ≤ ·)) (hb0 : 0 < b.length)
    (hfloor : b.getD (b.length - 1) 0 / m < h / m) :
    levelRookZonePrefix m (b ++ [h]) x = levelRookZoneProduct m b x := by
  change (∏ i ∈ range ((b ++ [h]).length - 1), levelRookZoneFactor m (b ++ [h]) x i) =
    ∏ i ∈ range b.length, levelRookZoneFactor m b x i
  rw [show (b ++ [h]).length - 1 = b.length by simp]
  apply prod_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  by_cases hil : i + 1 = b.length
  · have hget : (b ++ [h]).getD i 0 = b.getD i 0 := List.getD_append _ _ _ _ hi
    have hn : (b ++ [h]).getD (i + 1) 0 = h := by
      rw [hil, List.getD_append_right _ _ _ _ le_rfl]
      simp
    have hi' : i = b.length - 1 := by omega
    have hne : h / m ≠ b.getD i 0 / m := by simpa [hi'] using hfloor.ne'
    unfold levelRookZoneFactor
    rw [hget, hn]
    simp only [List.length_append, List.length_singleton, hil,
      show ¬b.length = b.length + 1 by omega, true_or, false_or, ite_true]
    rw [levelRookZoneRemainder_append, ite_eq_right hne, add_zero, ite_eq_left hne]
  · exact earlier_factor_append m b h x hb hfloor.le i (by omega)

end

end MetaMathlibExt
