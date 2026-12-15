/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECRecurrence
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bit masks of the elements of a list

A finite set of elements of a list `l` is encoded by the bit mask `setMask l S`, with bit `s` set
when the element at position `s` of `l` lies in `S`; `maskSet l P` decodes a mask. For a list
without duplicates the two are inverse on the subsets of the list and the masks below
`2 ^ l.length`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC

variable {α : Type*} [DecidableEq α]

-- The positions of `l` whose element lies in `S`.
def slotSet (l : List α) (S : Finset α) : Finset ℕ :=
  (Finset.range l.length).filter fun s => ∃ h : s < l.length, l[s] ∈ S

-- The bit mask of `S` over the positions of `l`.
def setMask (l : List α) (S : Finset α) : ℕ :=
  ∑ s ∈ slotSet l S, 2 ^ s

-- The elements of `l` whose position has its bit set in `P`.
def maskSet (l : List α) (P : ℕ) : Finset α :=
  l.toFinset.filter fun r => P.testBit (l.idxOf r)

theorem mem_maskSet {l : List α} {P : ℕ} {r : α} :
    r ∈ maskSet l P ↔ r ∈ l ∧ P.testBit (l.idxOf r) = true := by
  simp [maskSet]

theorem maskSet_subset (l : List α) (P : ℕ) : maskSet l P ⊆ l.toFinset :=
  Finset.filter_subset _ _

theorem sum_two_pow_lt (S : Finset ℕ) {k : ℕ} (hS : ∀ s ∈ S, s < k) :
    ∑ s ∈ S, 2 ^ s < 2 ^ k :=
  lt_of_le_of_lt (Finset.sum_le_sum_of_subset (fun s hs => Finset.mem_range.mpr (hS s hs)))
    (Nat.geomSum_lt le_rfl fun i hi => Finset.mem_range.mp hi)

theorem testBit_sum_two_pow (S : Finset ℕ) (k : ℕ) :
    (∑ s ∈ S, 2 ^ s).testBit k = decide (k ∈ S) := by
  induction S using Finset.induction_on_max generalizing k with
  | empty => simp
  | insert a S hlt ih =>
    have ha : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have hsum : ∑ s ∈ S, 2 ^ s < 2 ^ a := sum_two_pow_lt S hlt
    rw [Finset.sum_insert ha]
    rcases lt_trichotomy k a with hk | hk | hk
    · rw [Nat.testBit_two_pow_add_gt hk, ih]
      simp [Finset.mem_insert, hk.ne]
    · subst hk
      rw [Nat.testBit_two_pow_add_eq, ih]
      simp [ha]
    · have hlt' : 2 ^ a + ∑ s ∈ S, 2 ^ s < 2 ^ k :=
        calc 2 ^ a + ∑ s ∈ S, 2 ^ s < 2 ^ a + 2 ^ a := by omega
          _ = 2 ^ (a + 1) := by ring
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [Nat.testBit_eq_false_of_lt hlt']
      have hkS : k ∉ S := fun h => lt_asymm hk (hlt k h)
      simp [Finset.mem_insert, hk.ne', hkS]

theorem testBit_setMask (l : List α) (S : Finset α) (k : ℕ) :
    (setMask l S).testBit k = decide (∃ h : k < l.length, l[k] ∈ S) := by
  rw [setMask, testBit_sum_two_pow]
  simp only [slotSet, Finset.mem_filter, Finset.mem_range]
  apply Bool.decide_congr
  exact ⟨fun h => h.2, fun ⟨h, hk⟩ => ⟨h, h, hk⟩⟩

theorem setMask_lt (l : List α) (S : Finset α) : setMask l S < 2 ^ l.length :=
  sum_two_pow_lt _ fun s hs => Finset.mem_range.mp (Finset.mem_filter.mp hs).1

theorem maskSet_setMask {l : List α} (hl : l.Nodup) (S : Finset α) :
    maskSet l (setMask l S) = S ∩ l.toFinset := by
  ext r
  rw [mem_maskSet, testBit_setMask, Finset.mem_inter, List.mem_toFinset]
  constructor
  · rintro ⟨hr, h⟩
    obtain ⟨hi, hS⟩ := of_decide_eq_true h
    rw [List.getElem_idxOf hi] at hS
    exact ⟨hS, hr⟩
  · rintro ⟨hS, hr⟩
    have hi := List.idxOf_lt_length_iff.mpr hr
    exact ⟨hr, decide_eq_true ⟨hi, by rw [List.getElem_idxOf hi]; exact hS⟩⟩

theorem setMask_maskSet {l : List α} (hl : l.Nodup) {P : ℕ} (hP : P < 2 ^ l.length) :
    setMask l (maskSet l P) = P := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_setMask]
  by_cases hk : k < l.length
  · have e : (∃ h : k < l.length, l[k] ∈ maskSet l P) ↔ P.testBit k = true := by
      constructor
      · rintro ⟨h, hm⟩
        rw [mem_maskSet, hl.idxOf_getElem k h] at hm
        exact hm.2
      · intro hb
        exact ⟨hk, mem_maskSet.mpr ⟨List.getElem_mem hk, by rw [hl.idxOf_getElem k hk]; exact hb⟩⟩
    rw [Bool.decide_congr e]
    simp
  · have hP' : P < 2 ^ k := lt_of_lt_of_le hP (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt hP']
    simp [hk]

theorem setMask_inter_toFinset (l : List α) (S : Finset α) :
    setMask l (S ∩ l.toFinset) = setMask l S := by
  unfold setMask slotSet
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter, List.mem_toFinset]
  constructor
  · rintro ⟨hs, h, hS, -⟩
    exact ⟨hs, h, hS⟩
  · rintro ⟨hs, h, hS⟩
    exact ⟨hs, h, hS, List.getElem_mem h⟩

theorem setMask_eq_iff {l : List α} (hl : l.Nodup) {S S' : Finset α} :
    setMask l S = setMask l S' ↔ S ∩ l.toFinset = S' ∩ l.toFinset := by
  constructor
  · intro h
    rw [← maskSet_setMask hl S, ← maskSet_setMask hl S', h]
  · intro h
    rw [← setMask_inter_toFinset l S, h, setMask_inter_toFinset]

theorem sum_slots_eq_card {l : List α} (hl : l.Nodup) (P : ℕ) (p : α → Prop)
    [DecidablePred p] :
    (∑ s : Fin l.length, if P.testBit s = true ∧ p l[s] then 1 else 0) =
      ((maskSet l P).filter p).card := by
  have h1 : (∑ s : Fin l.length, if P.testBit s = true ∧ p l[s] then 1 else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin l.length => P.testBit s = true),
        if p l[s] then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : P.testBit s = true <;> simp [h]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, h1]
  refine Finset.sum_bij' (fun s _ => l[s])
    (fun r hr => ⟨l.idxOf r, List.idxOf_lt_length_iff.mpr (mem_maskSet.mp hr).1⟩)
    (fun s hs => ?_) (fun r hr => ?_) (fun s hs => ?_) (fun r hr => ?_) (fun s hs => rfl)
  · rw [Finset.mem_filter] at hs
    exact mem_maskSet.mpr ⟨List.getElem_mem s.isLt, by rw [hl.idxOf_getElem s s.isLt]; exact hs.2⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_maskSet.mp hr).2⟩
  · exact Fin.ext (hl.idxOf_getElem s s.isLt)
  · exact List.getElem_idxOf _

end Cslib.Bioinformatics.Haplotyping.CoverageMEC
