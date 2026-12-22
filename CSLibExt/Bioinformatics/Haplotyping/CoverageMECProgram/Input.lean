/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECAssembly
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.SplitIfs

/-!
# The input fields of the coverage MEC program

The values of the input fields for a fragment matrix with sorted coverage lists, and the allele
counts of the program as numbers of rows in a group with a given allele.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM

variable {m n : ℕ} (M : FragmentMatrix m n) (rows : Fin n → List (Fin m))

theorem input_rowCount (j k : ℕ) : inputValue M rows .rowCount j k = m := rfl

theorem input_siteCount (j k : ℕ) : inputValue M rows .siteCount j k = n := rfl

theorem input_depth {j : ℕ} (hj : j < n) (k : ℕ) :
    inputValue M rows .depth j k = (rows ⟨j, hj⟩).length := by
  simp [inputValue, hj]

theorem input_row {j k : ℕ} (hj : j < n) (hk : k < (rows ⟨j, hj⟩).length) :
    inputValue M rows .row j k = ((rows ⟨j, hj⟩)[k]).val := by
  simp [inputValue, hj, hk]

theorem input_row_lt (j k : ℕ) (hm : 0 < m) : inputValue M rows .row j k < m := by
  unfold inputValue
  split_ifs with hj
  · cases h : (rows ⟨j, hj⟩)[k]? with
    | none => simpa [h] using hm
    | some r => simp
  · exact hm

theorem input_row_le (j k : ℕ) : inputValue M rows .row j k ≤ m := by
  unfold inputValue
  split_ifs with hj
  · cases h : (rows ⟨j, hj⟩)[k]? with
    | none => simp
    | some r => simp
  · exact Nat.zero_le _

theorem input_allele_le (j k : ℕ) : inputValue M rows .allele j k ≤ 2 := by
  unfold inputValue
  split_ifs with hj
  · cases (rows ⟨j, hj⟩)[k]? with
    | none => simp
    | some r =>
      dsimp only
      cases M r ⟨j, hj⟩ with
      | none => simp
      | some b => cases b <;> simp
  · simp

theorem input_allele_eq_one {j k : ℕ} (hj : j < n) (hk : k < (rows ⟨j, hj⟩).length) :
    inputValue M rows .allele j k = 1 ↔ M (rows ⟨j, hj⟩)[k] ⟨j, hj⟩ = some false := by
  simp only [inputValue, hj, dite_true, List.getElem?_eq_getElem hk]
  cases M (rows ⟨j, hj⟩)[k] ⟨j, hj⟩ with
  | none => simp
  | some b => cases b <;> simp

theorem input_allele_eq_two {j k : ℕ} (hj : j < n) (hk : k < (rows ⟨j, hj⟩).length) :
    inputValue M rows .allele j k = 2 ↔ M (rows ⟨j, hj⟩)[k] ⟨j, hj⟩ = some true := by
  simp only [inputValue, hj, dite_true, List.getElem?_eq_getElem hk]
  cases M (rows ⟨j, hj⟩)[k] ⟨j, hj⟩ with
  | none => simp
  | some b => cases b <;> simp

-- The complement form of `sum_slots_eq_card`.
theorem sum_slots_eq_card_compl {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (P : ℕ)
    (p : α → Prop) [DecidablePred p] :
    (∑ s : Fin l.length, if P.testBit s = false ∧ p l[s] then 1 else 0) =
      ((l.toFinset \ maskSet l P).filter p).card := by
  have h1 : (∑ s : Fin l.length, if P.testBit s = false ∧ p l[s] then 1 else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin l.length => P.testBit s = false),
        if p l[s] then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : P.testBit s = false <;> simp [h]
  have hmem : ∀ r, r ∈ l.toFinset \ maskSet l P ↔ r ∈ l ∧ P.testBit (l.idxOf r) = false := by
    intro r
    rw [Finset.mem_sdiff, List.mem_toFinset, mem_maskSet]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨hr, by simpa [hr] using h⟩
    · rintro ⟨hr, h⟩
      exact ⟨hr, by simp [h]⟩
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, h1]
  refine Finset.sum_bij' (fun s _ => l[s])
    (fun r hr => ⟨l.idxOf r, List.idxOf_lt_length_iff.mpr ((hmem r).mp hr).1⟩)
    (fun s hs => ?_) (fun r hr => ?_) (fun s hs => ?_) (fun r hr => ?_) (fun s hs => rfl)
  · rw [Finset.mem_filter] at hs
    exact (hmem _).mpr ⟨List.getElem_mem s.isLt, by
      rw [Fin.getElem_fin, hl.idxOf_getElem s s.isLt]; exact hs.2⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ((hmem r).mp hr).2⟩
  · exact Fin.ext (hl.idxOf_getElem s s.isLt)
  · exact List.getElem_idxOf _

variable {M rows}

theorem cnt_eq_card {i : ℕ} (hi : i < n) (P : ℕ) (b : Bool) (v : ℕ)
    (p : Fin m → Prop) [DecidablePred p]
    (hp : ∀ k (hk : k < (rows ⟨i, hi⟩).length),
      inputValue M rows .allele i k = v ↔ p (rows ⟨i, hi⟩)[k]) :
    cnt (inputValue M rows) i P b v (rows ⟨i, hi⟩).length =
      ∑ s : Fin (rows ⟨i, hi⟩).length,
        if P.testBit s = b ∧ p (rows ⟨i, hi⟩)[s] then 1 else 0 := by
  rw [cnt, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact if_congr (and_congr Iff.rfl (hp s s.isLt)) rfl rfl

theorem cnt_true_one (h : IndexedCoverage M rows) {i : ℕ} (hi : i < n) (P : ℕ) :
    cnt (inputValue M rows) i P true 1 (rows ⟨i, hi⟩).length =
      ((maskSet (rows ⟨i, hi⟩) P).filter fun r => M r ⟨i, hi⟩ = some false).card := by
  have e := cnt_eq_card hi P true 1 (fun r : Fin m => M r ⟨i, hi⟩ = some false)
    (fun k hk => input_allele_eq_one M rows hi hk)
  rw [e]
  exact sum_slots_eq_card (h.nodup ⟨i, hi⟩) P (fun r => M r ⟨i, hi⟩ = some false)

theorem cnt_true_two (h : IndexedCoverage M rows) {i : ℕ} (hi : i < n) (P : ℕ) :
    cnt (inputValue M rows) i P true 2 (rows ⟨i, hi⟩).length =
      ((maskSet (rows ⟨i, hi⟩) P).filter fun r => M r ⟨i, hi⟩ = some true).card := by
  have e := cnt_eq_card hi P true 2 (fun r : Fin m => M r ⟨i, hi⟩ = some true)
    (fun k hk => input_allele_eq_two M rows hi hk)
  rw [e]
  exact sum_slots_eq_card (h.nodup ⟨i, hi⟩) P (fun r => M r ⟨i, hi⟩ = some true)

theorem cnt_false_one (h : IndexedCoverage M rows) {i : ℕ} (hi : i < n) (P : ℕ) :
    cnt (inputValue M rows) i P false 1 (rows ⟨i, hi⟩).length =
      ((coveringRows M ⟨i, hi⟩ \ maskSet (rows ⟨i, hi⟩) P).filter
        fun r => M r ⟨i, hi⟩ = some false).card := by
  have e := cnt_eq_card hi P false 1 (fun r : Fin m => M r ⟨i, hi⟩ = some false)
    (fun k hk => input_allele_eq_one M rows hi hk)
  rw [e, ← h.toFinset_eq]
  exact sum_slots_eq_card_compl (h.nodup ⟨i, hi⟩) P (fun r => M r ⟨i, hi⟩ = some false)

theorem cnt_false_two (h : IndexedCoverage M rows) {i : ℕ} (hi : i < n) (P : ℕ) :
    cnt (inputValue M rows) i P false 2 (rows ⟨i, hi⟩).length =
      ((coveringRows M ⟨i, hi⟩ \ maskSet (rows ⟨i, hi⟩) P).filter
        fun r => M r ⟨i, hi⟩ = some true).card := by
  have e := cnt_eq_card hi P false 2 (fun r : Fin m => M r ⟨i, hi⟩ = some true)
    (fun k hk => input_allele_eq_two M rows hi hk)
  rw [e, ← h.toFinset_eq]
  exact sum_slots_eq_card_compl (h.nodup ⟨i, hi⟩) P (fun r => M r ⟨i, hi⟩ = some true)

-- The column cost computed from the four allele counts.
theorem columnCost_eq_cnt (h : IndexedCoverage M rows) {i : ℕ} (hi : i < n) (P : ℕ) :
    columnCost M ⟨i, hi⟩ (maskSet (rows ⟨i, hi⟩) P) =
      min (cnt (inputValue M rows) i P true 1 (rows ⟨i, hi⟩).length)
        (cnt (inputValue M rows) i P true 2 (rows ⟨i, hi⟩).length) +
      min (cnt (inputValue M rows) i P false 1 (rows ⟨i, hi⟩).length)
        (cnt (inputValue M rows) i P false 2 (rows ⟨i, hi⟩).length) := by
  rw [cnt_true_one h, cnt_true_two h, cnt_false_one h, cnt_false_two h]
  rfl

theorem majority_eq_cnt (h : IndexedCoverage M rows) {i : ℕ} (hi : i < n) (P : ℕ) :
    majority M ⟨i, hi⟩ (maskSet (rows ⟨i, hi⟩) P) =
        decide (cnt (inputValue M rows) i P true 1 (rows ⟨i, hi⟩).length ≤
          cnt (inputValue M rows) i P true 2 (rows ⟨i, hi⟩).length) ∧
      majority M ⟨i, hi⟩ (coveringRows M ⟨i, hi⟩ \ maskSet (rows ⟨i, hi⟩) P) =
        decide (cnt (inputValue M rows) i P false 1 (rows ⟨i, hi⟩).length ≤
          cnt (inputValue M rows) i P false 2 (rows ⟨i, hi⟩).length) := by
  rw [cnt_true_one h, cnt_true_two h, cnt_false_one h, cnt_false_two h]
  exact ⟨rfl, rfl⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
