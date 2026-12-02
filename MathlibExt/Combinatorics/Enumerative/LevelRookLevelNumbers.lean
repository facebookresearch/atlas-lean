/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Level numbers of a Ferrers board

These elementary counting facts support the level-number factorization of
Barrese, Loehr, Remmel and Sagan. They do not prove that factorization.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*,
INTEGERS 24 (2024), Article A58, Section 2.2 and Theorem 4.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem mem_cells {b : List ℕ} {c : ℕ × ℕ} :
    c ∈ ferrersBoardCells b ↔ c.1 < b.length ∧ c.2 < b.getD c.1 0 := by
  simp only [ferrersBoardCells, mem_filter, mem_product, mem_range]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hi, hr⟩ => ⟨⟨hi, hr.trans_le ?_⟩, hr⟩⟩
  rw [b.getD_eq_getElem _ hi]
  exact List.le_sum_of_mem (List.getElem_mem hi)

/-- The number of cells cannot increase when moving up one level. Shifting
each cell down by `m` rows gives an injection into the preceding level. -/
theorem ferrers_level_card_succ_le (m : ℕ) (hm : 0 < m) (b : List ℕ) (l : ℕ) :
    ((ferrersBoardCells b).filter fun c => c.2 / m = l + 1).card ≤
      ((ferrersBoardCells b).filter fun c => c.2 / m = l).card := by
  let down (c : ℕ × ℕ) := (c.1, c.2 - m)
  have row_ge {c : ℕ × ℕ}
      (hc : c ∈ (ferrersBoardCells b).filter fun c => c.2 / m = l + 1) : m ≤ c.2 := by
    have hd := (mem_filter.mp hc).2
    have h := (Nat.le_div_iff_mul_le hm).mp (show 1 ≤ c.2 / m by omega)
    simpa only [Nat.one_mul] using h
  apply card_le_card_of_injOn down
  · intro c hc
    obtain ⟨hboard, hlevel⟩ := mem_filter.mp hc
    obtain ⟨hi, hr⟩ := mem_cells.mp hboard
    have hd := Nat.div_eq_sub_div hm (row_ge hc)
    apply mem_filter.mpr
    refine ⟨mem_cells.mpr ⟨hi, (Nat.sub_le _ _).trans_lt hr⟩, ?_⟩
    change (c.2 - m) / m = l
    omega
  · intro c hc d hd he
    have hcols := congrArg Prod.fst he
    have hrows := congrArg Prod.snd he
    change c.1 = d.1 at hcols
    apply Prod.ext hcols
    dsimp only [down] at hrows
    have hc' := row_ge hc
    have hd' := row_ge hd
    omega

/-- A board contained in `n` levels has every cell in one of levels
`0, ..., n - 1`. This is the ambient-height condition needed by the
level-number factorization. -/
theorem ferrers_cell_level_lt (m : ℕ) (hm : 0 < m) (b : List ℕ) (n : ℕ)
    (hbn : ∀ h ∈ b, h ≤ m * n) {c : ℕ × ℕ} (hc : c ∈ ferrersBoardCells b) :
    c.2 / m < n := by
  obtain ⟨hi, hr⟩ := mem_cells.mp hc
  have hh : b.getD c.1 0 ≤ m * n := by
    rw [b.getD_eq_getElem _ hi]
    exact hbn _ (List.getElem_mem hi)
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  simpa only [Nat.mul_comm n m] using hr.trans_le hh

/-- Summing the level numbers of a board contained in `n` levels counts
every cell exactly once. -/
theorem ferrersBoardCells_card_eq_sum_levels (m : ℕ) (hm : 0 < m) (b : List ℕ) (n : ℕ)
    (hbn : ∀ h ∈ b, h ≤ m * n) :
    (ferrersBoardCells b).card =
      ∑ l ∈ range n, ((ferrersBoardCells b).filter fun c => c.2 / m = l).card := by
  exact card_eq_sum_card_fiberwise
    (fun c hc => mem_range.mpr (ferrers_cell_level_lt m hm b n hbn hc))

end

end MetaMathlibExt
