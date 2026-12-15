/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECMasks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Set

/-!
# Projection and restriction keys as sums over slots

The program computes the mask of a projection by adding, over the selected slots of a list `l'`,
the power of two of the slot of the same element in a list `l` (`slotPow`), and the mask of a
restriction by adding the powers of two of the selected slots of `l` whose element lies in `l'`
(`sharedBit`). Both sums are the corresponding `setMask`s.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC

variable {α : Type*} [DecidableEq α]

def slotPow (l' l : List α) (s : ℕ) : ℕ :=
  match l'[s]? with
  | some r => if r ∈ l then 2 ^ l.idxOf r else 0
  | none => 0

def sharedBit (l l' : List α) (s : ℕ) : ℕ :=
  match l[s]? with
  | some r => if r ∈ l' then 1 else 0
  | none => 0

theorem sharedBit_le_one (l l' : List α) (s : ℕ) : sharedBit l l' s ≤ 1 := by
  unfold sharedBit
  split
  · split_ifs <;> simp
  · simp

theorem slotPow_lt (l' l : List α) (s : ℕ) : slotPow l' l s < 2 ^ l.length := by
  unfold slotPow
  split
  · rename_i r _
    split_ifs with hr
    · exact Nat.pow_lt_pow_right (by norm_num) (List.idxOf_lt_length_iff.mpr hr)
    · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem sum_sharedBit {l l' : List α} (hl : l.Nodup) (P : ℕ) :
    ∑ s ∈ Finset.range l.length,
        (if P.testBit s = true ∧ sharedBit l l' s = 1 then 2 ^ s else 0) =
      setMask l (maskSet l P ∩ l'.toFinset) := by
  rw [← Finset.sum_filter, setMask, slotSet]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hs, hb, hsh⟩
    refine ⟨hs, hs, ?_⟩
    rw [Finset.mem_inter, mem_maskSet, List.mem_toFinset, hl.idxOf_getElem s hs]
    refine ⟨⟨List.getElem_mem hs, hb⟩, ?_⟩
    unfold sharedBit at hsh
    rw [List.getElem?_eq_getElem hs] at hsh
    by_contra hn
    simp [hn] at hsh
  · rintro ⟨hs, -, hY⟩
    rw [Finset.mem_inter, mem_maskSet, List.mem_toFinset, hl.idxOf_getElem s hs] at hY
    refine ⟨hs, hY.1.2, ?_⟩
    unfold sharedBit
    rw [List.getElem?_eq_getElem hs]
    simp [hY.2]

theorem sum_slotPow {l' l : List α} (hl' : l'.Nodup) (hl : l.Nodup) (P : ℕ) :
    ∑ s ∈ Finset.range l'.length, (if P.testBit s = true then slotPow l' l s else 0) =
      setMask l (maskSet l' P) := by
  set g : ℕ → ℕ := fun s => match l'[s]? with
    | some r => 2 ^ l.idxOf r
    | none => 0
  set A := (Finset.range l'.length).filter
    (fun s => P.testBit s = true ∧ ∃ h : s < l'.length, l'[s] ∈ l)
  have hA : ∑ s ∈ Finset.range l'.length, (if P.testBit s = true then slotPow l' l s else 0) =
      ∑ s ∈ A, g s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s < l'.length := Finset.mem_range.mp hs
    simp only [slotPow, g, List.getElem?_eq_getElem hs', exists_prop, hs', true_and]
    by_cases hb : P.testBit s = true <;> by_cases hm : l'[s] ∈ l <;> simp [hb, hm]
  rw [hA, setMask]
  refine Finset.sum_bij'
    (fun s hs => l.idxOf l'[s]'(Finset.mem_range.mp (Finset.mem_filter.mp hs).1))
    (fun s'' hs'' => l'.idxOf l[s'']'(Finset.mem_range.mp (Finset.mem_filter.mp hs'').1))
    (fun s hs => ?_) (fun s'' hs'' => ?_) (fun s hs => ?_) (fun s'' hs'' => ?_)
    (fun s hs => ?_)
  · obtain ⟨hs1, hb, h, hm⟩ := Finset.mem_filter.mp hs
    have hi := List.idxOf_lt_length_iff.mpr hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, ?_⟩
    rw [List.getElem_idxOf hi, mem_maskSet, hl'.idxOf_getElem s h]
    exact ⟨List.getElem_mem h, hb⟩
  · obtain ⟨hs1, h, hm⟩ := Finset.mem_filter.mp hs''
    rw [mem_maskSet] at hm
    have hi := List.idxOf_lt_length_iff.mpr hm.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hm.2, hi, ?_⟩
    rw [List.getElem_idxOf hi]
    exact List.getElem_mem h
  · obtain ⟨-, -, h, hm⟩ := Finset.mem_filter.mp hs
    simp only [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)]
    exact hl'.idxOf_getElem s h
  · obtain ⟨-, h, hm⟩ := Finset.mem_filter.mp hs''
    rw [mem_maskSet] at hm
    simp only [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm.1)]
    exact hl.idxOf_getElem s'' h
  · have h : s < l'.length := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    simp [g, List.getElem?_eq_getElem h]

end Cslib.Bioinformatics.Haplotyping.CoverageMEC
