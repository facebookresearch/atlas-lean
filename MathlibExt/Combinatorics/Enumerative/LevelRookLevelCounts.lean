/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LevelRookLevelNumbers
public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneProduct
public import MathlibExt.Combinatorics.Enumerative.FerrersBoundary
import MathlibExt.Combinatorics.Enumerative.LevelRookAvailableRows
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.GetD
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting Ferrers-board cells in an arbitrary level

Every column contributes a full level, its boundary remainder, or no rows.
Summing the column fibers gives the level cardinality without requiring the
column heights to be sorted or bounded by an ambient square.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem mem_cells {b : List ℕ} {q : ℕ × ℕ} :
    q ∈ ferrersBoardCells b ↔ q.1 < b.length ∧ q.2 < b.getD q.1 0 := by
  simp only [ferrersBoardCells, mem_filter, mem_product, mem_range]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hi, hr⟩ => ⟨⟨hi, hr.trans_le ?_⟩, hr⟩⟩
  rw [b.getD_eq_getElem _ hi]
  exact List.le_sum_of_mem (List.getElem_mem hi)

private theorem row_level_card_all (m : ℕ) (hm : 0 < m) (h l : ℕ) :
    (((range h).filter fun r => r / m = l).card : ℤ) =
      (if l < h / m then (m : ℤ) else 0) +
        (if h / m = l then ((h % m : ℕ) : ℤ) else 0) := by
  by_cases hl : l ≤ h / m
  · rw [levelRookRowLevel_card m hm h l hl]
    by_cases he : l = h / m
    · subst l
      simp
    · have hlt : l < h / m := by omega
      simp [he, hlt, Ne.symm he]
  · have hempty : (range h).filter (fun r => r / m = l) = ∅ := by
      ext r
      simp only [mem_filter, mem_range, notMem_empty, iff_false]
      rintro ⟨hr, he⟩
      have hdiv := Nat.div_le_div_right (c := m) (Nat.le_of_lt hr)
      omega
    have hgt : h / m < l := by omega
    simp [hempty, hgt.not_gt, hgt.ne]

private theorem column_level_fiber (m : ℕ) (b : List ℕ) (l i : ℕ) (hi : i < b.length) :
    (((ferrersBoardCells b).filter fun q => q.2 / m = l).filter fun q => q.1 = i).card =
      ((range (b.getD i 0)).filter fun r => r / m = l).card := by
  apply card_bij (fun q _ => q.2)
  · intro q hq
    obtain ⟨hq, hcol⟩ := mem_filter.mp hq
    obtain ⟨hq, hlevel⟩ := mem_filter.mp hq
    have hrow := (mem_cells.mp hq).2
    exact mem_filter.mpr ⟨mem_range.mpr (by simpa [hcol] using hrow), hlevel⟩
  · intro q hq r hr he
    have hqcol := (mem_filter.mp hq).2
    have hrcol := (mem_filter.mp hr).2
    exact Prod.ext (hqcol.trans hrcol.symm) he
  · intro r hr
    obtain ⟨hr, hlevel⟩ := mem_filter.mp hr
    refine ⟨(i, r), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_cells.mpr ⟨hi, mem_range.mp hr⟩, hlevel⟩, rfl⟩

/-- A level contains `m` cells from every column whose boundary lies above it, together with
the boundary remainders of the columns ending in that level. No sortedness or height bound
is needed. -/
theorem levelRookLevel_card_eq (m : ℕ) (hm : 0 < m) (b : List ℕ) (l : ℕ) :
    (((ferrersBoardCells b).filter fun q => q.2 / m = l).card : ℤ) =
      (m : ℤ) *
          ((b.length - ferrersPrefixCount b.length (fun i => b.getD i 0 / m) l : ℕ) : ℤ) +
        levelRookZoneRemainder m b l := by
  classical
  let L := (ferrersBoardCells b).filter fun q => q.2 / m = l
  have htotal : L.card =
      ∑ i ∈ range b.length, ((range (b.getD i 0)).filter fun r => r / m = l).card := by
    calc
      L.card = ∑ i ∈ range b.length, (L.filter fun q => q.1 = i).card :=
        card_eq_sum_card_fiberwise (fun q hq =>
          mem_range.mpr (mem_cells.mp (mem_filter.mp hq).1).1)
      _ = _ := sum_congr rfl fun i hi => column_level_fiber m b l i (mem_range.mp hi)
  have hfull : ((range b.length).filter fun i => l < b.getD i 0 / m).card =
      b.length - ferrersPrefixCount b.length (fun i => b.getD i 0 / m) l := by
    have h := card_filter_add_card_filter_not (s := range b.length)
      (fun i => b.getD i 0 / m ≤ l)
    simp only [not_le, card_range] at h
    change ferrersPrefixCount b.length (fun i => b.getD i 0 / m) l + _ = b.length at h
    omega
  calc
    (L.card : ℤ) =
        ∑ i ∈ range b.length, (((range (b.getD i 0)).filter fun r => r / m = l).card : ℤ) := by
      simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) htotal
    _ = ∑ i ∈ range b.length,
        ((if l < b.getD i 0 / m then (m : ℤ) else 0) +
          (if b.getD i 0 / m = l then ((b.getD i 0 % m : ℕ) : ℤ) else 0)) := by
      exact sum_congr rfl fun i _ => row_level_card_all m hm (b.getD i 0) l
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, hfull]
      change _ + levelRookZoneRemainder m b l = _
      ring

end

end MetaMathlibExt
