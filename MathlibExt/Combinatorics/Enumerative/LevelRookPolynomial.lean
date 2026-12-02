/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LevelRookAvailableRows
public import MathlibExt.Combinatorics.Enumerative.LevelRookAppend
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Level-rook polynomial recurrences

The falling-factorial sum over placements records the same polynomial as the
sum of level-rook numbers. A second sum records the placements occupying a
specified level, for use in the zone-by-zone recurrence.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- The m-level rook polynomial evaluated at an integer, summed over placements. -/
def levelRookPolynomial (m : ℕ) (b : List ℕ) (x : ℤ) : ℤ :=
  ∑ F ∈ levelRookPlacements m b, mFallingFactorial x (b.length - F.card) m

/-- The part of the m-level rook polynomial coming from placements that occupy
the specified level `l`. -/
def levelRookOccupiedPolynomial (m : ℕ) (b : List ℕ) (l : ℕ) (x : ℤ) : ℤ :=
  ∑ F ∈ (levelRookPlacements m b).filter (fun F => l ∈ F.image (fun c => c.2 / m)),
    mFallingFactorial x (b.length - F.card) m

private theorem cell_lt {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ filePlacements b) {c : ℕ × ℕ} (hc : c ∈ F) :
    c.1 < b.length ∧ c.2 < b.getD c.1 0 := by
  have hcB := mem_powerset.mp (mem_filter.mp hF).1 hc
  simp only [ferrersBoardCells, mem_filter, mem_product, mem_range] at hcB
  exact ⟨hcB.1.1, hcB.2⟩

private theorem card_le_columns {m : ℕ} {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ levelRookPlacements m b) : F.card ≤ b.length := by
  have hfile := (mem_filter.mp hF).1
  have hc := (mem_filter.mp hfile).2
  rw [← hc, ← card_range b.length]
  apply card_le_card
  exact image_subset_iff.mpr fun c hc => mem_range.mpr (cell_lt hfile hc).1

/-- Grouping placements by cardinality gives the usual rook-number formula. -/
theorem levelRookPolynomial_eq_sum (m : ℕ) (b : List ℕ) (x : ℤ) :
    levelRookPolynomial m b x =
      ∑ k ∈ range (b.length + 1),
        (levelRookNumber m b k : ℤ) * mFallingFactorial x (b.length - k) m := by
  unfold levelRookPolynomial levelRookNumber
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (b.length + 1))
    (fun F hF => mem_range.mpr (Nat.lt_succ_of_le (card_le_columns hF)))
    (fun F => mFallingFactorial x (b.length - F.card) m)]
  apply sum_congr rfl
  intro k hk
  calc
    _ = ∑ F ∈ (levelRookPlacements m b).filter (fun F => F.card = k),
        mFallingFactorial x (b.length - k) m :=
      sum_congr rfl fun F hF => by rw [(mem_filter.mp hF).2]
    _ = _ := by simp

private theorem falling_succ (x : ℤ) (k m : ℕ) :
    mFallingFactorial x (k + 1) m = mFallingFactorial x k m * (x - m * k) :=
  prod_range_succ _ _

private theorem extension_sum (m : ℕ) (hm : 0 < m) (b : List ℕ) (h : ℕ)
    (hmax : ∀ a ∈ b, a ≤ h) (F : Finset (ℕ × ℕ)) (hF : F ∈ levelRookPlacements m b)
    (x : ℤ) :
    mFallingFactorial x (b.length + 1 - F.card) m +
      ∑ r ∈ levelRookAvailableRows m F h,
        mFallingFactorial x (b.length + 1 - (insert (b.length, r) F).card) m =
      mFallingFactorial x (b.length - F.card) m *
        (x + h - (m : ℤ) * b.length + ((m : ℤ) - (h % m : ℕ)) *
          (if h / m ∈ F.image (fun c => c.2 / m) then 1 else 0)) := by
  have hfile := (mem_filter.mp hF).1
  have hnew (r : ℕ) : (b.length, r) ∉ F := fun hc => (cell_lt hfile hc).1.false
  have hrows (c : ℕ × ℕ) (hc : c ∈ F) : c.2 < h := by
    obtain ⟨hi, hr⟩ := cell_lt hfile hc
    rw [b.getD_eq_getElem _ hi] at hr
    exact hr.trans_le (hmax _ (List.getElem_mem hi))
  have hinj := card_image_iff.mp (mem_filter.mp hF).2
  have hk := card_le_columns hF
  simp only [card_insert_of_notMem (hnew _), Nat.add_sub_add_right, sum_const, nsmul_eq_mul]
  rw [levelRookAvailableRows_card m hm F h hinj hrows,
    show b.length + 1 - F.card = b.length - F.card + 1 by omega,
    falling_succ, Nat.cast_sub hk]
  ring

/-- Let `m > 0`, let `B` have `n` columns, and let `h` be at least every height in `B`.
Write `P_B(x)` for the m-level rook polynomial and `Q_B(x)` for its contribution from
placements occupying level `h / m`. Appending a column of height `h` gives the polynomial
`(x + h - m * n) * P_B(x) + (m - h % m) * Q_B(x)`. -/
theorem levelRookPolynomial_append (m : ℕ) (hm : 0 < m) (b : List ℕ) (h : ℕ)
    (hmax : ∀ a ∈ b, a ≤ h) (x : ℤ) :
    levelRookPolynomial m (b ++ [h]) x =
      (x + h - (m : ℤ) * b.length) * levelRookPolynomial m b x +
        ((m : ℤ) - (h % m : ℕ)) * levelRookOccupiedPolynomial m b (h / m) x := by
  classical
  unfold levelRookPolynomial levelRookOccupiedPolynomial
  simp only [List.length_append, List.length_singleton]
  rw [sum_levelRookPlacements_append]
  calc
    _ = ∑ F ∈ levelRookPlacements m b,
        mFallingFactorial x (b.length - F.card) m *
          (x + h - (m : ℤ) * b.length + ((m : ℤ) - (h % m : ℕ)) *
            (if h / m ∈ F.image (fun c => c.2 / m) then 1 else 0)) :=
      sum_congr rfl fun F hF => extension_sum m hm b h hmax F hF x
    _ = _ := by
      have hp (F : Finset (ℕ × ℕ)) :
          mFallingFactorial x (b.length - F.card) m *
            (x + h - (m : ℤ) * b.length + ((m : ℤ) - (h % m : ℕ)) *
              (if h / m ∈ F.image (fun c => c.2 / m) then 1 else 0)) =
          (x + h - (m : ℤ) * b.length) * mFallingFactorial x (b.length - F.card) m +
            ((m : ℤ) - (h % m : ℕ)) *
              (if h / m ∈ F.image (fun c => c.2 / m) then
                mFallingFactorial x (b.length - F.card) m else 0) := by
        by_cases hc : h / m ∈ F.image (fun c => c.2 / m) <;> simp [hc] <;> ring
      simp_rw [hp]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_filter]

private theorem occupied_extension_sum (m : ℕ) (hm : 0 < m) (b : List ℕ) (h : ℕ)
    (hmax : ∀ a ∈ b, a ≤ h) (F : Finset (ℕ × ℕ)) (hF : F ∈ levelRookPlacements m b)
    (x : ℤ) :
    (if h / m ∈ F.image (fun c => c.2 / m) then
      mFallingFactorial x (b.length + 1 - F.card) m else 0) +
      ∑ r ∈ levelRookAvailableRows m F h,
        (if h / m ∈ (insert (b.length, r) F).image (fun c => c.2 / m) then
          mFallingFactorial x (b.length + 1 - (insert (b.length, r) F).card) m else 0) =
      (h % m : ℕ) * mFallingFactorial x (b.length - F.card) m +
        (x + (h / m * m : ℕ) - (m : ℤ) * b.length + m - (h % m : ℕ)) *
          (if h / m ∈ F.image (fun c => c.2 / m) then
            mFallingFactorial x (b.length - F.card) m else 0) := by
  classical
  by_cases hc : h / m ∈ F.image (fun c => c.2 / m)
  · simp only [hc, ite_eq_left, image_insert, mem_insert, or_true]
    have hext := extension_sum m hm b h hmax F hF x
    simp only [hc, ite_eq_left, mul_one] at hext
    rw [hext]
    have hd := Nat.div_add_mod h m
    rw [Nat.mul_comm m (h / m)] at hd
    have hd' : (h : ℤ) = (h / m * m : ℕ) + (h % m : ℕ) := by
      exact_mod_cast hd.symm
    rw [hd']
    ring
  · have hnew (r : ℕ) : (b.length, r) ∉ F :=
      fun hr => (cell_lt (mem_filter.mp hF).1 hr).1.false
    have hi (r : ℕ) : h / m ∈ (insert (b.length, r) F).image (fun c => c.2 / m) ↔
        r / m = h / m := by
      simp only [image_insert, mem_insert, hc, or_false, eq_comm]
    simp only [hc, ↓reduceIte, zero_add, hi, card_insert_of_notMem (hnew _),
      Nat.add_sub_add_right, mul_zero, add_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, levelRookAvailableRows_top_card m hm F h,
      ite_eq_right hc]

/-- Let `m > 0`, let `B` have `n` columns, and let `h` be at least every height in `B`.
Put `q = h / m` (the quotient) and `r = h % m` (the remainder). Write `P_B(x)` for the
m-level rook polynomial and `Q_B(x)` for its contribution from placements occupying level `q`.
After appending a column of height `h`, the contribution from placements occupying level `q` is
`r * P_B(x) + (x + m * q - m * n + m - r) * Q_B(x)`. -/
theorem levelRookOccupiedPolynomial_append (m : ℕ) (hm : 0 < m) (b : List ℕ) (h : ℕ)
    (hmax : ∀ a ∈ b, a ≤ h) (x : ℤ) :
    levelRookOccupiedPolynomial m (b ++ [h]) (h / m) x =
      (h % m : ℕ) * levelRookPolynomial m b x +
        (x + (h / m * m : ℕ) - (m : ℤ) * b.length + m - (h % m : ℕ)) *
          levelRookOccupiedPolynomial m b (h / m) x := by
  classical
  simp only [levelRookOccupiedPolynomial, levelRookPolynomial, sum_filter,
    List.length_append, List.length_singleton]
  rw [sum_levelRookPlacements_append]
  calc
    _ = ∑ F ∈ levelRookPlacements m b,
        ((h % m : ℕ) * mFallingFactorial x (b.length - F.card) m +
          (x + (h / m * m : ℕ) - (m : ℤ) * b.length + m - (h % m : ℕ)) *
            (if h / m ∈ F.image (fun c => c.2 / m) then
              mFallingFactorial x (b.length - F.card) m else 0)) :=
      sum_congr rfl fun F hF => occupied_extension_sum m hm b h hmax F hF x
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- A level at or above every column is unoccupied in every placement. -/
theorem levelRookOccupiedPolynomial_eq_zero (m : ℕ) (hm : 0 < m) (b : List ℕ) (l : ℕ)
    (hmax : ∀ a ∈ b, a ≤ l * m) (x : ℤ) :
    levelRookOccupiedPolynomial m b l x = 0 := by
  unfold levelRookOccupiedPolynomial
  apply sum_eq_zero
  intro F hF
  obtain ⟨hrook, hlevel⟩ := mem_filter.mp hF
  obtain ⟨c, hc, he⟩ := mem_image.mp hlevel
  obtain ⟨hi, hr⟩ := cell_lt (mem_filter.mp hrook).1 hc
  rw [b.getD_eq_getElem _ hi] at hr
  have hb := hmax _ (List.getElem_mem hi)
  have hlt : c.2 / m < l := (Nat.div_lt_iff_lt_mul hm).mpr (hr.trans_le hb)
  omega

end

end MetaMathlibExt
