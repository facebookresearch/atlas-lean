/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Available rows for appending a column to a level-rook placement

The full levels occupied by a placement each exclude `m` rows. The level
containing the column's top boundary excludes its remainder modulo `m`.
This is the row-counting step behind the zone factorization.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- Rows of a new column of height `h` whose levels contain no cell of `F`. -/
def levelRookAvailableRows (m : ℕ) (F : Finset (ℕ × ℕ)) (h : ℕ) : Finset ℕ :=
  (range h).filter fun r => r / m ∉ F.image (fun c => c.2 / m)

private theorem div_eq_iff_interval (m : ℕ) (hm : 0 < m) (r l : ℕ) :
    r / m = l ↔ l * m ≤ r ∧ r < (l + 1) * m := by
  rw [← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  omega

/-- A column has `m` rows in each complete level and its remainder rows in the boundary level.
The level is assumed not to lie above the boundary. -/
theorem levelRookRowLevel_card (m : ℕ) (hm : 0 < m) (h l : ℕ) (hl : l ≤ h / m) :
    ((range h).filter fun r => r / m = l).card = if l = h / m then h % m else m := by
  have hfloor : h / m * m ≤ h := Nat.div_mul_le_self _ _
  have hceil : h < (h / m + 1) * m := by
    have hd := Nat.div_add_mod h m
    have hr := Nat.mod_lt h hm
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm m (h / m)] at hd
    omega
  by_cases he : l = h / m
  · subst l
    rw [ite_eq_left rfl]
    have hf : (range h).filter (fun r => r / m = h / m) = Ico (h / m * m) h := by
      ext r
      simp only [mem_filter, mem_range, mem_Ico, div_eq_iff_interval m hm]
      omega
    rw [hf, Nat.card_Ico]
    have hd := Nat.div_add_mod h m
    rw [Nat.mul_comm m (h / m)] at hd
    omega
  · rw [ite_eq_right he]
    have hcap : (l + 1) * m ≤ h :=
      (Nat.mul_le_mul_right m (show l + 1 ≤ h / m by omega)).trans hfloor
    have hf : (range h).filter (fun r => r / m = l) = Ico (l * m) ((l + 1) * m) := by
      ext r
      simp only [mem_filter, mem_range, mem_Ico, div_eq_iff_interval m hm]
      omega
    rw [hf, Nat.card_Ico]
    simp [Nat.add_mul]

/-- If no two cells of `F` share a level and every cell is below height `h`,
the number of available rows is the full-column count minus the occupied
levels, correcting for the possibly incomplete top level. -/
theorem levelRookAvailableRows_card (m : ℕ) (hm : 0 < m) (F : Finset (ℕ × ℕ)) (h : ℕ)
    (hinj : Set.InjOn (fun c : ℕ × ℕ => c.2 / m) (F : Set (ℕ × ℕ)))
    (hrows : ∀ c ∈ F, c.2 < h) :
    ((levelRookAvailableRows m F h).card : ℤ) =
      h - (m : ℤ) * F.card + ((m : ℤ) - (h % m : ℕ)) *
        (if h / m ∈ F.image (fun c => c.2 / m) then 1 else 0) := by
  classical
  let L := F.image (fun c => c.2 / m)
  let D := (range h).filter fun r => r / m ∈ L
  have hL : L.card = F.card := card_image_of_injOn hinj
  have hle {l : ℕ} (hl : l ∈ L) : l ≤ h / m := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hl
    exact Nat.div_le_div_right (Nat.le_of_lt (hrows c hc))
  have hfiber (l : ℕ) (hl : l ∈ L) :
      D.filter (fun r => r / m = l) = (range h).filter (fun r => r / m = l) := by
    ext r
    simp only [D, mem_filter]
    exact ⟨fun ⟨⟨hr, _⟩, he⟩ => ⟨hr, he⟩,
      fun ⟨hr, he⟩ => ⟨⟨hr, he ▸ hl⟩, he⟩⟩
  have hf : D.card = ∑ l ∈ L, ((range h).filter fun r => r / m = l).card := by
    rw [card_eq_sum_card_fiberwise (f := fun r : ℕ => r / m) (s := D) (t := L)
      (fun r hr => (mem_filter.mp hr).2)]
    exact sum_congr rfl fun l hl => congrArg Finset.card (hfiber l hl)
  have hD : (D.card : ℤ) =
      (m : ℤ) * F.card + ((h % m : ℕ) - (m : ℤ)) *
        (if h / m ∈ L then 1 else 0) := by
    calc
      (D.card : ℤ) = ∑ l ∈ L, (((range h).filter fun r => r / m = l).card : ℤ) := by
        exact_mod_cast hf
      _ = ∑ l ∈ L, ((m : ℤ) + (if l = h / m then (h % m : ℕ) - (m : ℤ) else 0)) := by
        apply sum_congr rfl
        intro l hl
        rw [levelRookRowLevel_card m hm h l (hle hl)]
        by_cases he : l = h / m <;> simp [he]
      _ = _ := by
        rw [sum_add_distrib]
        by_cases hc : h / m ∈ L <;> simp [hc, hL, mul_comm]
  have ht : D.card + (levelRookAvailableRows m F h).card = h := by
    simpa only [D, levelRookAvailableRows, L, card_range] using
      card_filter_add_card_filter_not (s := range h) (fun r => r / m ∈ L)
  have ht' : (D.card : ℤ) + (levelRookAvailableRows m F h).card = h := by exact_mod_cast ht
  change _ = _ + _ * (if h / m ∈ L then 1 else 0)
  by_cases hc : h / m ∈ L <;> simp [hc] at hD ⊢ <;> omega

/-- The incomplete top level offers its remainder rows if unoccupied, and
offers no rows if that level is already occupied. -/
theorem levelRookAvailableRows_top_card (m : ℕ) (hm : 0 < m) (F : Finset (ℕ × ℕ)) (h : ℕ) :
    ((levelRookAvailableRows m F h).filter fun r => r / m = h / m).card =
      if h / m ∈ F.image (fun c => c.2 / m) then 0 else h % m := by
  classical
  by_cases hc : h / m ∈ F.image (fun c => c.2 / m)
  · rw [ite_eq_left hc]
    have he : (levelRookAvailableRows m F h).filter (fun r => r / m = h / m) = ∅ := by
      ext r
      simp only [levelRookAvailableRows, mem_filter]
      constructor
      · rintro ⟨⟨_, hn⟩, he⟩
        exact (hn (he ▸ hc)).elim
      · intro he
        exact (notMem_empty r he).elim
    rw [he, card_empty]
  · rw [ite_eq_right hc]
    have he : (levelRookAvailableRows m F h).filter (fun r => r / m = h / m) =
        (range h).filter (fun r => r / m = h / m) := by
      ext r
      simp only [levelRookAvailableRows, mem_filter]
      constructor
      · exact fun ⟨⟨hr, _⟩, he⟩ => ⟨hr, he⟩
      · rintro ⟨hr, he⟩
        refine ⟨⟨hr, ?_⟩, he⟩
        simpa only [he] using hc
    rw [he, levelRookRowLevel_card m hm h (h / m) le_rfl, ite_eq_left rfl]

end

end MetaMathlibExt
