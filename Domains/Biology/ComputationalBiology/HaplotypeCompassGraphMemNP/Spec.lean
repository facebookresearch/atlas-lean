/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Cells
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphDecision
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The pair conditions of the minimum weighted vertex removal problem

A set of removed SNPs and a phasing make a minimum weighted vertex removal certificate exactly
when every pair of kept SNPs that some fragment covers has a majority phase that the phasing
agrees with. This module states the majority rule on the columns of the fragment matrix with
counts, and shows that the existence of a certificate is the existence of a mask and a phasing of
length `m` that satisfy the pair conditions (`feasible_iff`) and that the pair conditions hold
exactly when the table cells all pass (`allOk_iff`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

theorem entryOfCode_eq (e : ℕ) :
    entryOfCode e = if hole e then none else some (allele e) := by
  rcases e with _ | _ | e <;> simp [entryOfCode, hole, allele]

/-- The entries of the rows at two columns. -/
def colPairs (rows : List (List ℕ)) (k l : ℕ) : List (ℕ × ℕ) :=
  rows.map fun r => (r.getD k 2, r.getD l 2)

def posP (p : ℕ × ℕ) : Bool := !hole p.1 && !hole p.2 && (allele p.1 == allele p.2)

def negP (p : ℕ × ℕ) : Bool := !hole p.1 && !hole p.2 && (allele p.1 != allele p.2)

/-- Number of rows reading the same allele at both columns. -/
def posCount (rows : List (List ℕ)) (k l : ℕ) : ℕ := ((colPairs rows k l).filter posP).length

/-- Number of rows reading different alleles at both columns. -/
def negCount (rows : List (List ℕ)) (k l : ℕ) : ℕ := ((colPairs rows k l).filter negP).length

theorem card_fin_filter {α : Type} (rows : List α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin rows.length => p (rows.get i)).card =
      (rows.filter fun r => decide (p r)).length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [Finset.card_filter] at ih ⊢
    refine (Fin.sum_univ_succ (n := rows.length)
      (fun i => if p ((r :: rows).get i) then (1 : ℕ) else 0)).trans ?_
    simp only [List.get_eq_getElem] at ih ⊢
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.filter_cons, Fin.val_zero]
    by_cases hr : p r
    · simp [hr, ih]; omega
    · simp [hr, ih]

def isE (a b : Option Bool) (p : ℕ × ℕ) : Bool :=
  decide (entryOfCode p.1 = a ∧ entryOfCode p.2 = b)

theorem weight_aux (xs : List (ℕ × ℕ)) :
    (((xs.filter (isE (some false) (some false))).length +
      (xs.filter (isE (some true) (some true))).length : ℕ) : ℤ) -
    ((xs.filter (isE (some false) (some true))).length +
      (xs.filter (isE (some true) (some false))).length : ℕ) =
    ((xs.filter posP).length : ℤ) - (xs.filter negP).length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨u, v⟩ := p
    simp only [List.filter_cons, isE, posP, negP, entryOfCode_eq u, entryOfCode_eq v] at ih ⊢
    by_cases hu : hole u = true <;> by_cases hv : hole v = true <;>
      by_cases hau : allele u = true <;> by_cases hav : allele v = true <;>
      simp [hu, hv, hau, hav] <;> omega

theorem filter_colPairs (rows : List (List ℕ)) (k l : ℕ) (f : ℕ × ℕ → Bool) :
    ((colPairs rows k l).filter f).length =
      (rows.filter fun r => f (r.getD k 2, r.getD l 2)).length := by
  unfold colPairs
  rw [List.filter_map, List.length_map]
  rfl

theorem pairCount_eq (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (k l : Fin m) (a b : Bool) :
    pairCount (matrixOf (m, rows, K)) k l a b =
      ((colPairs rows k l).filter (isE (some a) (some b))).length := by
  rw [filter_colPairs, pairCount]
  exact card_fin_filter rows
    (fun r => entryOfCode (r.getD k 2) = some a ∧ entryOfCode (r.getD l 2) = some b)

theorem weight_eq (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (k l : Fin m) :
    weight (matrixOf (m, rows, K)) k l = (posCount rows k l : ℤ) - negCount rows k l := by
  unfold weight
  rw [pairCount_eq, pairCount_eq, pairCount_eq, pairCount_eq]
  exact weight_aux (colPairs rows k l)

def bothP (p : ℕ × ℕ) : Bool := !hole p.1 && !hole p.2

theorem count_both (xs : List (ℕ × ℕ)) :
    (xs.filter posP).length + (xs.filter negP).length = (xs.filter bothP).length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨u, v⟩ := p
    simp only [List.filter_cons, posP, negP, bothP] at ih ⊢
    by_cases hu : hole u = true <;> by_cases hv : hole v = true <;>
      by_cases hau : allele u = true <;> by_cases hav : allele v = true <;>
      simp [hu, hv, hau, hav] <;> omega

theorem entryOfCode_ne_none_iff (e : ℕ) : entryOfCode e ≠ none ↔ hole e = false := by
  rw [entryOfCode_eq]
  by_cases h : hole e = true <;> simp [h]

theorem adj_iff (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (k l : Fin m) :
    (compassGraph (matrixOf (m, rows, K))).Adj k l ↔
      k ≠ l ∧ 0 < posCount rows k l + negCount rows k l := by
  change (k ≠ l ∧ ∃ i : Fin rows.length, matrixOf (m, rows, K) i k ≠ none ∧
    matrixOf (m, rows, K) i l ≠ none) ↔ _
  refine and_congr_right fun _ => ?_
  unfold posCount negCount
  rw [count_both, List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨((rows.get i).getD k 2, (rows.get i).getD l 2), List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨rows.get i, List.get_mem rows i, rfl⟩
    · have h1' := (entryOfCode_ne_none_iff _).mp h1
      have h2' := (entryOfCode_ne_none_iff _).mp h2
      simp only [bothP, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨h1', h2'⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hmem, hb⟩ := List.mem_filter.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    simp only [bothP, Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact ⟨i, (entryOfCode_ne_none_iff _).mpr hb.1, (entryOfCode_ne_none_iff _).mpr hb.2⟩

theorem majorityPhase_iff (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (k l : Fin m) (hk hl : Bool) :
    majorityPhase (matrixOf (m, rows, K)) k l = some (hk == hl) ↔
      (negCount rows k l < posCount rows k l ∧ hk = hl) ∨
        (posCount rows k l < negCount rows k l ∧ hk ≠ hl) := by
  have hw := weight_eq m rows K k l
  unfold majorityPhase
  rw [hw]
  generalize posCount rows k l = P
  generalize negCount rows k l = N
  split_ifs with h1 h2 <;> cases hk <;> cases hl <;> simp <;> omega

theorem posP_swap (p : ℕ × ℕ) : posP p.swap = posP p := by
  obtain ⟨u, v⟩ := p
  simp only [posP, Prod.swap_prod_mk]
  cases hole u <;> cases hole v <;> cases allele u <;> cases allele v <;> rfl

theorem negP_swap (p : ℕ × ℕ) : negP p.swap = negP p := by
  obtain ⟨u, v⟩ := p
  simp only [negP, Prod.swap_prod_mk]
  cases hole u <;> cases hole v <;> cases allele u <;> cases allele v <;> rfl

theorem colPairs_swap (rows : List (List ℕ)) (k l : ℕ) :
    colPairs rows l k = (colPairs rows k l).map Prod.swap := by
  simp [colPairs, List.map_map, Function.comp_def]

theorem posCount_comm (rows : List (List ℕ)) (k l : ℕ) : posCount rows l k = posCount rows k l := by
  unfold posCount
  rw [colPairs_swap, List.filter_map, List.length_map]
  simp [Function.comp_def, posP_swap]

theorem negCount_comm (rows : List (List ℕ)) (k l : ℕ) : negCount rows l k = negCount rows k l := by
  unfold negCount
  rw [colPairs_swap, List.filter_map, List.length_map]
  simp [Function.comp_def, negP_swap]

theorem pick_sum (ws : List ℕ) (Lm : List Bool) :
    (Cslib.Complexity.Karp.SSVerify.pick ws Lm).sum =
      ∑ k ∈ Finset.range ws.length, (if Lm.getD k false then ws.getD k 0 else (0 : ℕ)) := by
  induction ws generalizing Lm with
  | nil => simp [Cslib.Complexity.Karp.SSVerify.pick]
  | cons a as ih =>
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, ih, List.length_cons,
      Finset.sum_range_succ']
    have h0 : (if Lm.headD false then a else 0) =
        (if Lm.getD 0 false then (a :: as).getD 0 0 else (0 : ℕ)) := by
      rcases Lm with _ | ⟨b, t⟩ <;> simp
    have h1 : ∀ k, (if Lm.tail.getD k false then as.getD k 0 else (0 : ℕ)) =
        (if Lm.getD (k + 1) false then (a :: as).getD (k + 1) 0 else 0) := by
      intro k
      rcases Lm with _ | ⟨b, t⟩ <;> simp
    simp only [h0, h1, add_comm]

def AllPairs (rows : List (List ℕ)) (m : ℕ) (Lm hm : List Bool) : Prop :=
  ∀ k l, k < l → l < m → Lm.getD k false = false → Lm.getD l false = false →
    PairOK (posCount rows k l) (negCount rows k l) (hm.getD k false) (hm.getD l false)

theorem getD_ofFn {m : ℕ} (g : Fin m → Bool) (k : ℕ) (hk : k < m) :
    (List.ofFn g).getD k false = g ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem pairOK_symm (P N : ℕ) (a b : Bool) : PairOK P N a b ↔ PairOK P N b a := by
  unfold PairOK
  cases a <;> cases b <;> simp

/-- On a pair of distinct columns, the compass condition is the pair condition. -/
theorem adj_imp_iff (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (k l : Fin m) (hk hl : Bool)
    (hne : k ≠ l) :
    ((compassGraph (matrixOf (m, rows, K))).Adj k l →
        majorityPhase (matrixOf (m, rows, K)) k l = some (hk == hl)) ↔
      PairOK (posCount rows k l) (negCount rows k l) hk hl := by
  rw [adj_iff, majorityPhase_iff]
  unfold PairOK
  constructor
  · intro h
    by_cases h0 : posCount rows k l + negCount rows k l = 0
    · exact Or.inl h0
    · exact Or.inr (h ⟨hne, by omega⟩)
  · rintro (h0 | h) ⟨-, hpos⟩
    · omega
    · exact h

theorem feasible_iff (m : ℕ) (rows : List (List ℕ)) (K : ℕ) (ws : List ℕ) (K' : ℕ)
    (hws : ws.length = m) :
    IsMWVRFeasible (matrixOf (m, rows, K)) (fun k : Fin m => ws.getD k 0) K' ↔
      ∃ Lm hm : List Bool, Lm.length = m ∧ hm.length = m ∧
        (Cslib.Complexity.Karp.SSVerify.pick ws Lm).sum ≤ K' ∧ AllPairs rows m Lm hm := by
  constructor
  · rintro ⟨L, hL, h, hh⟩
    refine ⟨List.ofFn fun k : Fin m => decide (k ∈ L), List.ofFn h, by simp, by simp, ?_, ?_⟩
    · rw [pick_sum, hws]
      have : ∑ k ∈ Finset.range m,
          (if (List.ofFn fun k : Fin m => decide (k ∈ L)).getD k false then ws.getD k 0
            else (0 : ℕ)) = ∑ k ∈ L, ws.getD k 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if (List.ofFn fun k : Fin m =>
          decide (k ∈ L)).getD k false then ws.getD k 0 else (0 : ℕ)) m]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp
      rw [this]
      exact hL
    · intro k l hkl hl hk0 hl0
      have hk : k < m := hkl.trans hl
      rw [getD_ofFn _ k hk] at hk0
      rw [getD_ofFn _ l hl] at hl0
      rw [getD_ofFn _ k hk, getD_ofFn _ l hl]
      simp only [decide_eq_false_iff_not] at hk0 hl0
      exact (adj_imp_iff m rows K ⟨k, hk⟩ ⟨l, hl⟩ (h ⟨k, hk⟩) (h ⟨l, hl⟩)
        (fun e => (Nat.ne_of_lt hkl) (congrArg Fin.val e))).mp (hh hk0 hl0)
  · rintro ⟨Lm, hm, hLm, hhm, hsum, hall⟩
    refine ⟨Finset.univ.filter fun k : Fin m => Lm.getD k false = true, ?_,
      fun k => hm.getD k false, ?_⟩
    · rw [pick_sum, hws] at hsum
      rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun k => if Lm.getD k false then
        ws.getD k 0 else (0 : ℕ)) m] at *
      exact hsum
    · intro k l hk hl hadj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hk hl
      have hne : k ≠ l := (compassGraph (matrixOf (m, rows, K))).ne_of_adj hadj
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : (k : ℕ) ≠ l) with hlt | hgt
      · exact (adj_imp_iff m rows K k l _ _ hne).mpr (hall k l hlt l.2 hk hl) hadj
      · refine (adj_imp_iff m rows K k l _ _ hne).mpr ((pairOK_symm _ _ _ _).mp ?_) hadj
        have h := hall l k hgt k.2 hl hk
        rwa [posCount_comm, negCount_comm] at h

theorem posCount_eq (rows : List (List ℕ)) (k l : ℕ) :
    posCount rows k l =
      ((rows.map fun r => ((r.map cls).getD k (true, false), (r.map cls).getD l (true,
          false))).filter
        posE).length := by
  unfold posCount colPairs
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 2
  funext r
  simp only [Function.comp_def, cls_getD]
  rfl

theorem negCount_eq (rows : List (List ℕ)) (k l : ℕ) :
    negCount rows k l =
      ((rows.map fun r => ((r.map cls).getD k (true, false), (r.map cls).getD l (true,
          false))).filter
        negE).length := by
  unfold negCount colPairs
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 2
  funext r
  simp only [Function.comp_def, cls_getD]
  rfl

theorem allOk_iff (rows : List (List ℕ)) (m : ℕ) (Lm hm : List Bool)
    (hr : ∀ r ∈ rows, r.length = m) (hL : Lm.length = m) (hh : hm.length = m) :
    AllPairs rows m Lm hm ↔
      ∀ c ∈ finalTab (List.zip Lm hm) (rows.map fun r => r.map cls), okCell c = true := by
  have hLh : (List.zip Lm hm).length = m := by simp [hL, hh]
  have hrows : ∀ u ∈ rows.map (fun r => r.map cls), u.length = m := by
    intro u hu
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hu
    simpa using hr r hr'
  have xs_eq : ∀ k l : ℕ, List.map (fun u : List E => (u.getD k (true, false), u.getD l (true,
      false)))
      (rows.map fun r => r.map cls) =
      rows.map fun r => ((r.map cls).getD k (true, false), (r.map cls).getD l (true, false)) := by
    intro k l
    simp [List.map_map, Function.comp_def]
  rw [finalTab_eq m _ _ hLh hrows, List.forall_mem_map]
  simp only [Prod.forall, mem_pairIdxs, okCell_foldCell, xs_eq, ← posCount_eq, ← negCount_eq]
  constructor
  · intro h k l ⟨hkl, hl⟩
    have hk : k < m := lt_of_le_of_lt hkl hl
    rw [getD_zip Lm hm k (by omega) (by omega), getD_zip Lm hm l (by omega) (by omega)]
    by_cases hkl' : k = l
    · left; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hkl'
    · have hlt : k < l := lt_of_le_of_ne hkl hkl'
      by_cases hk0 : Lm.getD k false = true
      · left; simp only [Bool.or_eq_true]; exact Or.inl (Or.inl hk0)
      · by_cases hl0 : Lm.getD l false = true
        · left; simp only [Bool.or_eq_true]; exact Or.inl (Or.inr hl0)
        · right
          exact h k l hlt hl (by simpa using hk0) (by simpa using hl0)
  · intro h k l hkl hl hk0 hl0
    have hk : k < m := hkl.trans hl
    have := h k l ⟨hkl.le, hl⟩
    rw [getD_zip Lm hm k (by omega) (by omega), getD_zip Lm hm l (by omega) (by omega)] at this
    rcases this with h1 | h1
    · exfalso
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with (h1 | h1) | h1
      · have h1' : Lm.getD k false = true := h1
        rw [hk0] at h1'; exact absurd h1' (by decide)
      · have h1' : Lm.getD l false = true := h1
        rw [hl0] at h1'; exact absurd h1' (by decide)
      · exact Nat.ne_of_lt hkl h1
    · exact h1

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
