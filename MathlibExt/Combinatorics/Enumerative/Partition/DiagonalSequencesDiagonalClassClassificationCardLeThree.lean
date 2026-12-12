/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Multinomial
import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalMaxPartitionSpec


/-!
# Diagonal classes of size at most three

For a partition of `n ≥ 1` whose diagonal class has one, two or three members, the product
formula `card_diagonalClass_eq_prod_choose` restricts its diagonal sequence to the families
of Corollary 7 (1)–(3), or to the listed exceptional sequences. Explicit partitions with those
diagonal sequences then exhaust the class and give its set of part multisets.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
  INTEGERS 25 (2025), Article A60 (arXiv:2412.06856), Corollary 7 (1)–(3).
-/

namespace MetaMathlibExt

private theorem diagonal_zero_tail {n : ℕ} (p : Nat.Partition n) (k : ℕ)
    (hk : 1 ≤ k) (hz : diagonalSequence p.parts k = 0) :
    ∀ r, diagonalSequence p.parts (k + r) = 0 := by
  intro r
  induction r with
  | zero => simpa only [Nat.add_zero] using hz
  | succ r ih =>
    have hs := (diagonalSequence_succ_le_and_antitone p (k + r - 1)).2
    rw [show k + r - 1 + 1 = k + r by omega,
      show k + r - 1 + 2 = k + (r + 1) by omega, ih] at hs
    exact Nat.eq_zero_of_le_zero (hs (Nat.zero_le _))
open Finset YoungDiagram in
private theorem diagonal_parameters {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∃ q L, 1 ≤ q ∧ q ≤ L ∧
      (∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j) ∧
      diagonalSequence p.parts (q + 1) ≠ q + 1 ∧
      diagonalSequence p.parts L ≠ 0 ∧ diagonalSequence p.parts (L + 1) = 0 ∧
      (∀ k, L < k → diagonalSequence p.parts k = 0) := by
  classical
  let d := diagonalSequence p.parts
  have hcells : (ofPartition p).cells.Nonempty := by
    apply card_pos.mp
    change 0 < (ofPartition p).card
    simpa only [card_ofPartition] using hn
  obtain ⟨c, hc⟩ := hcells
  have horigin : (0, 0) ∈ ofPartition p :=
    (ofPartition p).up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  have hd1 : d 1 = 1 := by
    simpa only [d, Finset.Nat.antidiagonal_zero, filter_singleton, ite_eq_left horigin,
      card_singleton] using diagonalSequence_succ_eq_card p 0
  let B := (ofPartition p).cells.sup (fun c => c.1 + c.2)
  have hdB : d (B + 2) = 0 := by
    change diagonalSequence p.parts (B + 2) = 0
    rw [show B + 2 = (B + 1) + 1 by omega, diagonalSequence_succ_eq_card,
      card_eq_zero, filter_eq_empty_iff]
    intro c hc hcμ
    have hle : c.1 + c.2 ≤ B := le_sup (f := fun c : ℕ × ℕ => c.1 + c.2) hcμ
    have heq := mem_antidiagonal.mp hc
    omega
  have hexq : ∃ i, d (i + 1) ≠ i + 1 := ⟨B + 1, by rw [hdB]; omega⟩
  let q := Nat.find hexq
  have hq' : d (q + 1) ≠ q + 1 := Nat.find_spec hexq
  have hq : ∀ j ∈ Icc 1 q, d j = j := by
    intro j hj
    have hj' := mem_Icc.mp hj
    have h := Nat.find_min hexq (show j - 1 < q by omega)
    simpa only [show j - 1 + 1 = j by omega, not_not] using h
  have hqpos : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := by omega
    exact hq' (by simpa [hq0] using hd1)
  have hexL : ∃ i, d (i + 1) = 0 := ⟨B + 1, hdB⟩
  let L := Nat.find hexL
  have hL' : d (L + 1) = 0 := Nat.find_spec hexL
  have hLpos : 1 ≤ L := by
    by_contra h
    have hL0 : L = 0 := by omega
    have := hL'
    rw [hL0, hd1] at this
    omega
  have hL : d L ≠ 0 := by
    have h := Nat.find_min hexL (show L - 1 < L by omega)
    simpa only [show L - 1 + 1 = L by omega] using h
  have hqL : q ≤ L := by
    by_contra h
    have := hq (L + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    omega
  have htail := diagonal_zero_tail p (L + 1) (by omega) hL'
  refine ⟨q, L, hqpos, hqL, hq, hq', hL, hL', ?_⟩
  intro k hk
  have heq : L + 1 + (k - (L + 1)) = k := by omega
  simpa only [heq] using htail (k - (L + 1))
open Finset in
private theorem singleton_last_eq_staircase {n : ℕ} (p : Nat.Partition n)
    (q L : ℕ) (hqL : q ≤ L)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1)
    (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0)
    (hc : (diagonalClass p).card = 1) : L = q := by
  by_contra hne
  have hmem : L - 1 ∈ Ico q L := mem_Ico.mpr ⟨by omega, by omega⟩
  have hprod := card_diagonalClass_eq_prod_choose p q L hq hq' hL hL'
  have hdvd := dvd_prod_of_mem (fun i =>
    ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
      (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2)) + 1).choose
        (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1)) hmem
  rw [← hprod, hc] at hdvd
  have heq := Nat.choose_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  rw [show L - 1 + 1 = L by omega, show L - 1 + 2 = L + 1 by omega,
    hL', Nat.sub_zero] at heq
  rcases heq with h | h <;> omega
private theorem staircase_sum_choose (q : ℕ) (hq : 1 ≤ q) :
    (List.range' 1 q).sum = (q + 1).choose 2 := by
  have h := Nat.sum_range_add_choose (q - 1) 1
  rw [show q - 1 + 1 = q by omega] at h
  simp only [Nat.choose_one_right] at h
  rw [List.range'_eq_map_range, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_range]
  change (∑ i ∈ Finset.range q, (1 + i)) = (q + 1).choose 2
  simpa only [Nat.add_comm] using h
private theorem singleton_classification {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (diagonalClass p).card = 1 →
      ∃ q, 1 ≤ q ∧ n = (q + 1).choose 2 ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q) ∧
        (diagonalClass p).image (·.parts) =
          {(((List.range' 1 q).reverse : List ℕ) : Multiset ℕ)} := by
  classical
  intro hc
  obtain ⟨q, L, hqpos, hqL, hq, hq', hL, hL', htail⟩ := diagonal_parameters hn p
  have hLq := singleton_last_eq_staircase p q L hqL hq hq' hL hL' hc
  subst L
  have hcell (i j : ℕ) : (i, j) ∈ YoungDiagram.ofPartition p ↔ i + j < q := by
    constructor
    · intro hij
      by_contra h
      have hz := htail (i + j + 1) (by omega)
      rw [diagonalSequence_succ_eq_card, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hz
      exact hz (Finset.mem_antidiagonal.mpr rfl : (i, j) ∈ Finset.antidiagonal (i + j)) hij
    · intro hij
      have hfull := hq (i + j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have heq : ((Finset.antidiagonal (i + j)).filter
          fun c => c ∈ YoungDiagram.ofPartition p) = Finset.antidiagonal (i + j) := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [Finset.Nat.card_antidiagonal, ← diagonalSequence_succ_eq_card, hfull]
      have hm : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
      rw [← heq] at hm
      exact (Finset.mem_filter.mp hm).2
  have hrow (i : ℕ) : (YoungDiagram.ofPartition p).rowLen i = q - i := by
    have h₁ := hcell i (q - i)
    have h₂ := hcell i (YoungDiagram.ofPartition p |>.rowLen i)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h₁ h₂
    omega
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = q := by
    have h₁ := hcell q 0
    have h₂ := hcell (YoungDiagram.ofPartition p |>.colLen 0) 0
    rw [YoungDiagram.mem_iff_lt_colLen] at h₁ h₂
    omega
  have hmax : diagonalMaxPartition q (fun _ => 0) = (List.range' 1 q).reverse := by
    simp only [diagonalMaxPartition, Finset.sum_const_zero, Nat.add_zero, List.reverse_range']
    congr 1
    funext i
    omega
  have hparts : p.parts = ((List.range' 1 q).reverse : Multiset ℕ) := by
    calc
      _ = ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) := by simp
      _ = ((List.range q).map (fun i => q - i) : Multiset ℕ) := by
        simp only [YoungDiagram.rowLens, hcol]
        rw [funext hrow]
      _ = ((List.range' 1 q).reverse : Multiset ℕ) := by
        rw [List.reverse_range']
        congr 2
        funext i
        omega
  have hdiag : diagonalSequence p.parts = diagonalOfList (List.range' 1 q) := by
    rw [hparts, ← hmax]
    have h := diagonalSequence_max_eq_min_and_multiset q (fun _ => 0)
    have hz : (List.range q).reverse.flatMap
        (fun j => List.replicate 0 (j + 1)) = [] := by
      simp [List.flatMap_eq_nil_iff]
    simpa only [diagonalNormalForm, hz, List.append_nil] using h.1.trans h.2.1
  have hsize : n = (q + 1).choose 2 := by
    rw [← p.parts_sum, hparts, Multiset.sum_coe, List.sum_reverse]
    exact staircase_sum_choose q hqpos
  have hclass : diagonalClass p = {p} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have hpa : p = a := Finset.mem_singleton.mp (ha ▸ mem_diagonalClass_self p)
    simpa only [hpa] using ha
  refine ⟨q, hqpos, hsize, hdiag, ?_⟩
  rw [hclass, Finset.image_singleton, hparts]
open Finset in
private theorem prime_class_flat_tail {n c : ℕ} (p : Nat.Partition n)
    (q L : ℕ) (hqpos : 1 ≤ q) (hqL : q ≤ L)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1)
    (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0)
    (hprime : c.Prime) (hc : (diagonalClass p).card = c) :
    q < L ∧
      (∀ j, q < j → j ≤ L → diagonalSequence p.parts j = diagonalSequence p.parts L) ∧
      ((diagonalSequence p.parts (L - 1) - diagonalSequence p.parts L) +
          diagonalSequence p.parts L + 1).choose
        (diagonalSequence p.parts (L - 1) - diagonalSequence p.parts L + 1) = c := by
  let d := diagonalSequence p.parts
  let b (i : ℕ) := d i - d (i + 1)
  let f (i : ℕ) := (b i + b (i + 1) + 1).choose (b i + 1)
  have hprod : (diagonalClass p).card = ∏ i ∈ Ico q L, f i := by
    simpa only [f, b, d, Nat.add_assoc] using
      card_diagonalClass_eq_prod_choose p q L hq hq' hL hL'
  have hqLt : q < L := by
    by_contra h
    have heq : L = q := by omega
    rw [heq, Ico_self, prod_empty] at hprod
    exact hprime.ne_one (hc.symm.trans hprod)
  have hlast : L - 1 ∈ Ico q L := mem_Ico.mpr ⟨by omega, by omega⟩
  have hdvd : f (L - 1) ∣ c := by
    rw [← hc, hprod]
    exact dvd_prod_of_mem f hlast
  have hfactor : f (L - 1) = c := by
    rcases hprime.eq_one_or_self_of_dvd _ hdvd with h | h
    · have heq := Nat.choose_eq_one_iff.mp h
      dsimp only [f, b, d] at heq
      rw [show L - 1 + 1 = L by omega, show L + 1 = L + 1 from rfl, hL',
        Nat.sub_zero] at heq
      rcases heq with h | h <;> omega
    · exact h
  have herase : (∏ i ∈ (Ico q L).erase (L - 1), f i) = 1 := by
    have h := prod_erase_mul (Ico q L) f hlast
    rw [hfactor, ← hprod, hc] at h
    exact Nat.eq_of_mul_eq_mul_right hprime.pos (by simpa only [Nat.one_mul] using h)
  have hmono : ∀ i, q ≤ i → d (i + 1) ≤ d i := by
    apply Nat.le_induction
    · have heq := hq q (mem_Icc.mpr ⟨hqpos, le_rfl⟩)
      have hbound := (diagonalSequence_succ_le_and_antitone p q).1.1
      change d (q + 1) ≤ d q + 1 at hbound
      change d q = q at heq
      change d (q + 1) ≠ q + 1 at hq'
      omega
    · intro i hi ih
      simpa only [Nat.add_assoc] using (diagonalSequence_succ_le_and_antitone p i).2 ih
  have hflat (j : ℕ) (hqj : q < j) (hjL : j < L) : d j = d (j + 1) := by
    have hm : j - 1 ∈ (Ico q L).erase (L - 1) := by
      rw [mem_erase, mem_Ico]
      omega
    have hdvd := dvd_prod_of_mem f hm
    rw [herase] at hdvd
    have heq := Nat.choose_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
    have hb : b j = 0 := by
      rw [show j - 1 + 1 = j by omega] at heq
      rcases heq with h | h <;> omega
    have hm := hmono j (by omega)
    dsimp only [b] at hb
    omega
  refine ⟨hqLt, ?_, ?_⟩
  · intro j hqj hjL
    have heq : ∀ r, j + r ≤ L → d j = d (j + r) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        exact (ih (by omega)).trans (hflat (j + r) (by omega) (by omega))
    simpa only [Nat.add_sub_of_le hjL] using heq (L - j) (by omega)
  · dsimp only [f, b, d] at hfactor
    simpa only [show L - 1 + 1 = L by omega, hL', Nat.sub_zero] using hfactor
private theorem small_choose_bounds (a b : ℕ) (hb : 0 < b) :
    a + 2 ≤ (a + b + 1).choose (a + 1) ∧
      b + 1 ≤ (a + b + 1).choose (a + 1) := by
  constructor
  · have h := Nat.choose_le_choose (a + 1) (show a + 2 ≤ a + b + 1 by omega)
    simpa only [show a + 2 = (a + 1) + 1 from rfl, Nat.choose_succ_self_right] using h
  · rw [← Nat.choose_symm (show a + 1 ≤ a + b + 1 by omega),
      show a + b + 1 - (a + 1) = b by omega]
    have h := Nat.choose_le_choose b (show b + 1 ≤ a + b + 1 by omega)
    simpa only [Nat.choose_succ_self_right] using h
private theorem choose_eq_two_parameters (a b : ℕ) (hb : 0 < b)
    (hc : (a + b + 1).choose (a + 1) = 2) : a = 0 ∧ b = 1 := by
  have h := small_choose_bounds a b hb
  omega
private theorem choose_eq_three_parameters (a b : ℕ) (hb : 0 < b)
    (hc : (a + b + 1).choose (a + 1) = 3) :
    (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by
  have h := small_choose_bounds a b hb
  have ha : a ≤ 1 := by omega
  have hb' : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> simp_all [Nat.choose]
private theorem sequence_of_flat_tail {n : ℕ} (p : Nat.Partition n) (q L r : ℕ)
    (hqL : q ≤ L)
    (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hflat : ∀ j, q < j → j ≤ L → diagonalSequence p.parts j = r)
    (htail : ∀ j, L < j → diagonalSequence p.parts j = 0) :
    diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate (L - q) r) := by
  funext j
  cases j with
  | zero => simp [diagonalSequence, diagonalOfList]
  | succ j =>
    simp only [diagonalOfList, List.getD_cons_succ]
    by_cases hjq : j < q
    · have hlen : j < (List.range' 1 q).length := by simpa only [List.length_range'] using hjq
      rw [List.getD_append _ _ _ _ hlen, List.getD_eq_getElem _ _ hlen,
        List.getElem_range'_1]
      simpa only [Nat.add_comm] using hq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_range']; omega),
        List.length_range']
      by_cases hjL : j < L
      · rw [List.getD_replicate r (by omega)]
        exact hflat (j + 1) (by omega) (by omega)
      · rw [List.getD_eq_default _ _ (by simp only [List.length_replicate]; omega)]
        exact htail (j + 1) (by omega)
private theorem double_sequence_classification {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hc : (diagonalClass p).card = 2) :
    (∃ q k, 1 ≤ q ∧ 2 ≤ k ∧ diagonalSequence p.parts =
      diagonalOfList (List.range' 1 q ++ List.replicate k 1)) ∨
      diagonalSequence p.parts = diagonalOfList [1, 1] := by
  obtain ⟨q, L, hqpos, hqL, hq, hq', hL, hL', htail⟩ := diagonal_parameters hn p
  obtain ⟨hqLt, hflat, hchoose⟩ :=
    prime_class_flat_tail p q L hqpos hqL hq hq' hL hL' Nat.prime_two hc
  obtain ⟨ha, hr⟩ := choose_eq_two_parameters
    (diagonalSequence p.parts (L - 1) - diagonalSequence p.parts L)
    (diagonalSequence p.parts L) (Nat.pos_of_ne_zero hL) hchoose
  have hd := sequence_of_flat_tail p q L 1 hqL hq (by simpa only [hr] using hflat) htail
  by_cases hk : L = q + 1
  · have hqeq := hq q (Finset.mem_Icc.mpr ⟨hqpos, le_rfl⟩)
    have hqone : q = 1 := by
      rw [hr, hk, show q + 1 - 1 = q by omega, hqeq] at ha
      omega
    right
    simpa [hqone, hk, List.range'_succ] using hd
  · exact Or.inl ⟨q, L - q, hqpos, by omega, hd⟩
private theorem triple_sequence_classification {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hc : (diagonalClass p).card = 3) :
    (∃ q k, 2 ≤ q ∧ 2 ≤ k ∧ diagonalSequence p.parts =
      diagonalOfList (List.range' 1 q ++ List.replicate k 2)) ∨
      diagonalSequence p.parts = diagonalOfList [1, 2, 1] ∨
      diagonalSequence p.parts = diagonalOfList [1, 2, 2] := by
  obtain ⟨q, L, hqpos, hqL, hq, hq', hL, hL', htail⟩ := diagonal_parameters hn p
  obtain ⟨hqLt, hflat, hchoose⟩ :=
    prime_class_flat_tail p q L hqpos hqL hq hq' hL hL' Nat.prime_three hc
  rcases choose_eq_three_parameters
      (diagonalSequence p.parts (L - 1) - diagonalSequence p.parts L)
      (diagonalSequence p.parts L) (Nat.pos_of_ne_zero hL) hchoose with ⟨ha, hr⟩ | ⟨ha, hr⟩
  · have hk : L = q + 1 := by
      by_contra h
      have hj := hflat (L - 1) (by omega) (by omega)
      rw [hj, Nat.sub_self] at ha
      omega
    have hqeq := hq q (Finset.mem_Icc.mpr ⟨hqpos, le_rfl⟩)
    have hqtwo : q = 2 := by
      rw [hr, hk, show q + 1 - 1 = q by omega, hqeq] at ha
      omega
    have hd := sequence_of_flat_tail p q L 1 hqL hq (by simpa only [hr] using hflat) htail
    right
    left
    simpa [hqtwo, hk, List.range'_succ] using hd
  · have hqeq := hq q (Finset.mem_Icc.mpr ⟨hqpos, le_rfl⟩)
    have hnext := hflat (q + 1) (by omega) (by omega)
    rw [hr] at hnext
    have hbound := (diagonalSequence_succ_le_and_antitone p q).1.1
    have hqtwo : 2 ≤ q := by omega
    have hd := sequence_of_flat_tail p q L 2 hqL hq (by simpa only [hr] using hflat) htail
    by_cases hk : L = q + 1
    · have hq2 : q = 2 := by
        rw [hr, hk, show q + 1 - 1 = q by omega, hqeq] at ha
        omega
      right
      right
      simpa [hq2, hk, List.range'_succ] using hd
    · exact Or.inl ⟨q, L - q, hqtwo, by omega, hd⟩
open Finset YoungDiagram in
private theorem sum_diagonals {n : ℕ} (p : Nat.Partition n) (L : ℕ)
    (htail : ∀ k, L < k → diagonalSequence p.parts k = 0) :
    ∑ k ∈ range L, diagonalSequence p.parts (k + 1) = n := by
  have hmaps : Set.MapsTo (fun c : ℕ × ℕ => c.1 + c.2) (ofPartition p).cells (range L) := by
    intro c hc
    apply mem_range.mpr
    change c.1 + c.2 < L
    by_contra h
    have hz := htail (c.1 + c.2 + 1) (by omega)
    rw [diagonalSequence_succ_eq_card, card_eq_zero, filter_eq_empty_iff] at hz
    exact hz (mem_antidiagonal.mpr rfl) hc
  have h := card_eq_sum_card_fiberwise hmaps
  calc
    _ = ∑ k ∈ range L, ((ofPartition p).cells.filter (fun c => c.1 + c.2 = k)).card := by
      apply sum_congr rfl
      intro k hk
      rw [diagonalSequence_succ_eq_card]
      congr 1
      ext c
      simp only [mem_filter, mem_antidiagonal]
      change (c.1 + c.2 = k ∧ c ∈ (ofPartition p).cells) ↔
        (c ∈ (ofPartition p).cells ∧ c.1 + c.2 = k)
      exact and_comm
    _ = (ofPartition p).card := h.symm
    _ = n := card_ofPartition p
private theorem size_of_sequence {n : ℕ} (p : Nat.Partition n) (l : List ℕ)
    (hd : diagonalSequence p.parts = diagonalOfList l) : n = l.sum := by
  have ht (k : ℕ) (hk : l.length < k) : diagonalSequence p.parts k = 0 := by
    rw [hd, diagonalOfList, List.getD_eq_default _ _ (by simp only [List.length_cons]; omega)]
  have h := sum_diagonals p l.length ht
  simp only [hd, diagonalOfList, List.getD_cons_succ] at h
  calc
    n = ∑ k ∈ Finset.range l.length, l.getD k 0 := h.symm
    _ = l.toFinsupp.sum (fun _ a => a) :=
      (Finsupp.sum_of_support_subset l.toFinsupp l.toFinsupp_support_subset
        (fun _ a => a) (fun _ _ => rfl)).symm
    _ = l.sum := l.toFinsupp_sum
private theorem sequence_eq_of_values {n : ℕ} (p : Nat.Partition n) (l : List ℕ)
    (hv : ∀ j ∈ Finset.Icc 0 l.length, diagonalSequence p.parts j = diagonalOfList l j)
    (hz : diagonalSequence p.parts (l.length + 1) = 0) :
    diagonalSequence p.parts = diagonalOfList l := by
  funext j
  by_cases hj : j ≤ l.length
  · exact hv j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩)
  · have h := diagonal_zero_tail p (l.length + 1) (by omega) hz (j - (l.length + 1))
    rw [show l.length + 1 + (j - (l.length + 1)) = j by omega] at h
    rw [h, diagonalOfList, List.getD_eq_default _ _ (by simp only [List.length_cons]; omega)]
private theorem one_tail_normal (q k : ℕ) (hq : 1 ≤ q) :
    diagonalNormalForm q (fun j => if j = 1 then k else 0) =
      List.range' 1 q ++ List.replicate k 1 := by
  have hrange : List.range q = 0 :: List.range' 1 (q - 1) := by
    rw [List.range_eq_range', show q = q - 1 + 1 by omega, List.range'_succ]
    rfl
  have hf : ((List.range' 1 (q - 1)).reverse.flatMap
      (fun j => List.replicate (if j + 1 = 1 then k else 0) (j + 1))) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    have hj' := List.mem_range'_1.mp (List.mem_reverse.mp hj)
    simp only [ite_eq_right (show j + 1 ≠ 1 by omega), List.replicate_zero]
  rw [diagonalNormalForm, hrange, List.reverse_cons, List.flatMap_append, hf]
  simp
private theorem one_tail_max (q k : ℕ) (hq : 1 ≤ q) :
    diagonalMaxPartition q (fun j => if j = 1 then k else 0) =
      (q + k) :: (List.range' 1 (q - 1)).reverse := by
  have hrange : List.range q = 0 :: List.range' 1 (q - 1) := by
    rw [List.range_eq_range', show q = q - 1 + 1 by omega, List.range'_succ]
    rfl
  rw [diagonalMaxPartition, hrange, List.map_cons]
  congr 1
  · simp [Finset.sum_ite_eq', Finset.mem_Icc, hq]
  · rw [List.reverse_range', List.range'_eq_map_range, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hs : (∑ i ∈ Finset.Icc (1 + j + 1) q, if i = 1 then k else 0) = 0 := by
      simp [Finset.sum_ite_eq', Finset.mem_Icc]
    simp only [Function.comp_apply]
    rw [hs]
    omega
private theorem one_tail_min (q k : ℕ) (hq : 1 ≤ q) :
    diagonalMinPartition q (fun j => if j = 1 then k else 0) =
      (List.range' 1 q).reverse ++ List.replicate k 1 := by
  have hrange : List.range q = 0 :: List.range' 1 (q - 1) := by
    rw [List.range_eq_range', show q = q - 1 + 1 by omega, List.range'_succ]
    rfl
  have hf : ((List.range' 1 (q - 1)).reverse.flatMap
      (fun j => List.replicate ((if j + 1 = 1 then k else 0) + 1) (j + 1))) =
      (List.range' 2 (q - 1)).reverse := by
    calc
      _ = (List.range' 1 (q - 1)).reverse.map (fun j => j + 1) := by
        rw [List.map_eq_flatMap]
        apply List.flatMap_congr
        intro j hj
        have hj' := List.mem_range'_1.mp (List.mem_reverse.mp hj)
        simp only [ite_eq_right (show j + 1 ≠ 1 by omega), Nat.zero_add, List.replicate_one]
      _ = _ := by
        rw [List.map_reverse, List.range'_eq_map_range, List.map_map,
          List.range'_eq_map_range]
        congr 2
        funext j
        simp only [Function.comp_apply]
        omega
  rw [diagonalMinPartition, hrange, List.reverse_cons, List.flatMap_append, hf]
  rw [show q = q - 1 + 1 by omega, List.range'_succ, List.reverse_cons]
  simp [List.replicate_succ, List.append_assoc]
private theorem two_family_class {n : ℕ} (p : Nat.Partition n) (q k : ℕ)
    (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hd : diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate k 1))
    (hc : (diagonalClass p).card = 2) :
    n = (q + 1).choose 2 + k ∧
      (diagonalClass p).image (·.parts) =
        {(((q + k) :: (List.range' 1 (q - 1)).reverse : List ℕ) : Multiset ℕ),
          (((List.range' 1 q).reverse ++ List.replicate k 1 : List ℕ) : Multiset ℕ)} := by
  classical
  have hsize := size_of_sequence p _ hd
  rw [List.sum_append, staircase_sum_choose q hq, List.sum_replicate,
    smul_eq_mul, Nat.mul_one] at hsize
  let s (j : ℕ) := if j = 1 then k else 0
  have hbase : (q + 1).choose 2 = q * (q + 1) / 2 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel, Nat.mul_comm]
  have hspec := diagonalMaxPartition_spec n q (by omega) s (by
    simp only [s, mul_ite, Nat.mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, le_rfl, hq, and_self, ite_eq_left, Nat.one_mul]
    rw [← hbase, ← hsize])
  let a : Nat.Partition n :=
    ⟨(diagonalMaxPartition q s : Multiset ℕ),
      by intro x hx; exact diagonalMaxPartition_pos q s x (Multiset.mem_coe.mp hx),
      by simpa only [Multiset.sum_coe] using hspec.1.1⟩
  let b : Nat.Partition n :=
    ⟨(((List.range' 1 q).reverse ++ List.replicate k 1 : List ℕ) : Multiset ℕ), by
      intro x hx
      simp only [Multiset.mem_coe, List.mem_append, List.mem_reverse, List.mem_range'_1,
        List.mem_replicate] at hx
      rcases hx with hx | hx <;> omega,
      by simpa only [Multiset.sum_coe, List.sum_append, List.sum_reverse,
        staircase_sum_choose q hq, List.sum_replicate, smul_eq_mul, Nat.mul_one] using hsize.symm⟩
  have ha : a ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    change diagonalSequence ↑(diagonalMaxPartition q s) = diagonalSequence p.parts
    rw [hd, ← one_tail_normal q k hq]
    exact (diagonalSequence_max_eq_min_and_multiset q s).1.trans
      (diagonalSequence_max_eq_min_and_multiset q s).2.1
  have hb : b ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    change diagonalSequence ↑((List.range' 1 q).reverse ++ List.replicate k 1 : List ℕ) = _
    rw [← one_tail_min q k hq, hd, ← one_tail_normal q k hq]
    exact (diagonalSequence_max_eq_min_and_multiset q s).2.1
  have hab : a ≠ b := by
    intro heq
    have hcard := congrArg (fun p : Nat.Partition n => p.parts.card) heq
    change (diagonalMaxPartition q s).length =
      ((List.range' 1 q).reverse ++ List.replicate k 1).length at hcard
    simp only [diagonalMaxPartition, List.length_map, List.length_range, List.length_append,
      List.length_reverse, List.length_range', List.length_replicate] at hcard
    omega
  have hclass : {a, b} = diagonalClass p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact Finset.mem_singleton.mp hx ▸ hb
    · rw [hc, Finset.card_pair hab]
  refine ⟨hsize, ?_⟩
  rw [← hclass, Finset.image_insert, Finset.image_singleton]
  change ({(diagonalMaxPartition q s : Multiset ℕ),
    (((List.range' 1 q).reverse ++ List.replicate k 1 : List ℕ) : Multiset ℕ)} :
      Finset (Multiset ℕ)) = _
  rw [one_tail_max q k hq]
private theorem exceptional_two_class {n : ℕ} (p : Nat.Partition n)
    (hd : diagonalSequence p.parts = diagonalOfList [1, 1])
    (hc : (diagonalClass p).card = 2) :
    n = 2 ∧ (diagonalClass p).image (·.parts) = {{2}, {1, 1}} := by
  classical
  have hsize := size_of_sequence p [1, 1] hd
  change n = 2 at hsize
  subst n
  let a : Nat.Partition 2 := Nat.Partition.ofMultiset {2}
  have ha : a ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values a [1, 1] (by decide +kernel) (by decide +kernel)).trans hd.symm
  let b : Nat.Partition 2 := Nat.Partition.ofMultiset {1, 1}
  have hb : b ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values b [1, 1] (by decide +kernel) (by decide +kernel)).trans hd.symm
  have hclass : {a, b} = diagonalClass p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · rw [hc]
      decide +kernel
  refine ⟨rfl, ?_⟩
  rw [← hclass]
  simp only [Finset.image_insert, Finset.image_singleton]
  rfl
private theorem exceptional_three_one_class {n : ℕ} (p : Nat.Partition n)
    (hd : diagonalSequence p.parts = diagonalOfList [1, 2, 1])
    (hc : (diagonalClass p).card = 3) :
    n = 4 ∧ (diagonalClass p).image (·.parts) = {{3, 1}, {2, 2}, {2, 1, 1}} := by
  classical
  have hsize := size_of_sequence p [1, 2, 1] hd
  change n = 4 at hsize
  subst n
  let a : Nat.Partition 4 := Nat.Partition.ofMultiset {3, 1}
  have ha : a ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values a [1, 2, 1] (by decide +kernel) (by decide +kernel)).trans hd.symm
  let b : Nat.Partition 4 := Nat.Partition.ofMultiset {2, 2}
  have hb : b ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values b [1, 2, 1] (by decide +kernel) (by decide +kernel)).trans hd.symm
  let c : Nat.Partition 4 := Nat.Partition.ofMultiset {2, 1, 1}
  have hcmem : c ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values c [1, 2, 1] (by decide +kernel) (by decide +kernel)).trans hd.symm
  have hclass : {a, b, c} = diagonalClass p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hcmem
    · rw [hc]
      decide +kernel
  refine ⟨rfl, ?_⟩
  rw [← hclass]
  simp only [Finset.image_insert, Finset.image_singleton]
  rfl
private theorem exceptional_three_two_class {n : ℕ} (p : Nat.Partition n)
    (hd : diagonalSequence p.parts = diagonalOfList [1, 2, 2])
    (hc : (diagonalClass p).card = 3) :
    n = 5 ∧ (diagonalClass p).image (·.parts) = {{3, 2}, {3, 1, 1}, {2, 2, 1}} := by
  classical
  have hsize := size_of_sequence p [1, 2, 2] hd
  change n = 5 at hsize
  subst n
  let a : Nat.Partition 5 := Nat.Partition.ofMultiset {3, 2}
  have ha : a ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values a [1, 2, 2] (by decide +kernel) (by decide +kernel)).trans hd.symm
  let b : Nat.Partition 5 := Nat.Partition.ofMultiset {3, 1, 1}
  have hb : b ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values b [1, 2, 2] (by decide +kernel) (by decide +kernel)).trans hd.symm
  let c : Nat.Partition 5 := Nat.Partition.ofMultiset {2, 2, 1}
  have hcmem : c ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    exact (sequence_eq_of_values c [1, 2, 2] (by decide +kernel) (by decide +kernel)).trans hd.symm
  have hclass : {a, b, c} = diagonalClass p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hcmem
    · rw [hc]
      decide +kernel
  refine ⟨rfl, ?_⟩
  rw [← hclass]
  simp only [Finset.image_insert, Finset.image_singleton]
  rfl
open Finset YoungDiagram in
private def crossDiagram (q k : ℕ) : YoungDiagram where
  cells := ((range (q + k)) ×ˢ (range (q + k))).filter
    fun c => c.1 + c.2 < q ∨ c.1 = 0 ∨ c.2 = 0
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨a, b⟩ ⟨hai, hbj⟩ hc
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hc ⊢
    omega
open Finset in
private theorem mem_crossDiagram (q k i j : ℕ) :
    (i, j) ∈ crossDiagram q k ↔
      i < q + k ∧ j < q + k ∧ (i + j < q ∨ i = 0 ∨ j = 0) := by
  change (i, j) ∈ (crossDiagram q k).cells ↔ _
  simp only [crossDiagram, mem_filter, mem_product, mem_range]
  exact and_assoc
open Finset YoungDiagram in
private theorem cross_diagonal {n : ℕ} (q k : ℕ) (hq : 2 ≤ q)
    (hn : (crossDiagram q k).card = n) :
    diagonalSequence ((crossDiagram q k).toPartition hn).parts =
      diagonalOfList (List.range' 1 q ++ List.replicate k 2) := by
  let μ := crossDiagram q k
  let p := μ.toPartition hn
  have hdiag (t : ℕ) : diagonalSequence p.parts (t + 1) =
      if t < q then t + 1 else if t < q + k then 2 else 0 := by
    rw [diagonalSequence_succ_eq_card, ofPartition_toPartition]
    by_cases ht : t < q
    · have hf : ((antidiagonal t).filter fun c => c ∈ μ) = antidiagonal t := by
        ext c
        rcases c with ⟨i, j⟩
        simp only [mem_filter, mem_antidiagonal]
        rw [mem_crossDiagram]
        omega
      rw [hf, Finset.Nat.card_antidiagonal, ite_eq_left ht]
    · by_cases htk : t < q + k
      · have hf : ((antidiagonal t).filter fun c => c ∈ μ) = {(0, t), (t, 0)} := by
          ext c
          rcases c with ⟨i, j⟩
          simp only [mem_filter, mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
          rw [mem_crossDiagram]
          omega
        rw [hf, card_pair (by intro h; simp only [Prod.mk.injEq] at h; omega),
          ite_eq_right ht, ite_eq_left htk]
      · have hf : ((antidiagonal t).filter fun c => c ∈ μ) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro c hc hcμ
          rcases c with ⟨i, j⟩
          rw [mem_crossDiagram] at hcμ
          have hsum := mem_antidiagonal.mp hc
          omega
        rw [hf, card_empty, ite_eq_right ht, ite_eq_right htk]
  funext t
  cases t with
  | zero => simp [diagonalSequence, diagonalOfList]
  | succ t =>
    rw [hdiag]
    simp only [diagonalOfList, List.getD_cons_succ]
    by_cases ht : t < q
    · have hl : t < (List.range' 1 q).length := by simpa using ht
      rw [ite_eq_left ht, List.getD_append _ _ _ _ hl,
        List.getD_eq_getElem _ _ hl, List.getElem_range'_1]
      omega
    · rw [ite_eq_right ht, List.getD_append_right _ _ _ _ (by simp; omega),
        List.length_range']
      by_cases htk : t < q + k
      · rw [ite_eq_left htk, List.getD_replicate 2 (by omega)]
      · rw [ite_eq_right htk, List.getD_eq_default _ _ (by simp; omega)]
open YoungDiagram in
private theorem cross_rowLens (q k : ℕ) (hq : 2 ≤ q) :
    (crossDiagram q k).rowLens =
      (q + k) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (k + 1) 1) := by
  let μ := crossDiagram q k
  let f (i : ℕ) := if i = 0 then q + k else
    if i < q - 1 then q - i else if i < q + k then 1 else 0
  have hm (i j : ℕ) : (i, j) ∈ μ ↔ j < f i := by
    rw [mem_crossDiagram]
    dsimp only [f]
    split_ifs <;> omega
  have hr (i : ℕ) : μ.rowLen i = f i := by
    have h₁ := hm i (f i)
    have h₂ := hm i (μ.rowLen i)
    rw [mem_iff_lt_rowLen] at h₁ h₂
    omega
  have hc : μ.colLen 0 = q + k := by
    have h₁ := mem_crossDiagram q k (q + k) 0
    have h₂ := mem_crossDiagram q k (μ.colLen 0) 0
    rw [mem_iff_lt_colLen] at h₁ h₂
    dsimp only [μ] at h₂ ⊢
    omega
  have hrange : List.range (q + k) =
      0 :: (List.range' 1 (q - 2) ++ List.range' (q - 1) (k + 1)) := by
    rw [List.range_eq_range', show q + k = (q - 2 + (k + 1)) + 1 by omega,
      List.range'_succ]
    congr 1
    rw [show q - 1 = 1 + 1 * (q - 2) by omega, List.range'_append]
  have hmid : (List.range' 1 (q - 2)).map f = (List.range' 2 (q - 2)).reverse := by
    rw [List.range'_eq_map_range, List.reverse_range', List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [Function.comp_apply, f]
    rw [ite_eq_right (show 1 + j ≠ 0 by omega), ite_eq_left (show 1 + j < q - 1 by omega)]
    omega
  have hend : (List.range' (q - 1) (k + 1)).map f = List.replicate (k + 1) 1 := by
    calc
      _ = (List.range' (q - 1) (k + 1)).map (fun _ => 1) := by
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range'_1.mp hj
        simp only [f]
        rw [ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show ¬j < q - 1 by omega),
          ite_eq_left (show j < q + k by omega)]
      _ = _ := by rw [List.map_const', List.length_range']
  change μ.rowLens = _
  rw [rowLens, hc, funext hr, hrange, List.map_cons, List.map_append, hmid, hend]
  simp only [f, ite_eq_left rfl]
private theorem two_tail_normal (q k : ℕ) (hq : 2 ≤ q) :
    diagonalNormalForm q (fun j => if j = 2 then k else 0) =
      List.range' 1 q ++ List.replicate k 2 := by
  have hrange : List.range q = 0 :: 1 :: List.range' 2 (q - 2) := by
    rw [List.range_eq_range', show q = q - 2 + 1 + 1 by omega,
      List.range'_succ, List.range'_succ]
    rfl
  have hf : ((List.range' 2 (q - 2)).reverse.flatMap
      (fun j => List.replicate (if j + 1 = 2 then k else 0) (j + 1))) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    have hj' := List.mem_range'_1.mp (List.mem_reverse.mp hj)
    simp only [ite_eq_right (show j + 1 ≠ 2 by omega), List.replicate_zero]
  rw [diagonalNormalForm, hrange, List.reverse_cons, List.reverse_cons,
    List.flatMap_append, List.flatMap_append, hf]
  simp
private theorem two_tail_max (q k : ℕ) (hq : 2 ≤ q) :
    diagonalMaxPartition q (fun j => if j = 2 then k else 0) =
      [q + k, q - 1 + k] ++ (List.range' 1 (q - 2)).reverse := by
  have hrange : List.range q = 0 :: 1 :: List.range' 2 (q - 2) := by
    rw [List.range_eq_range', show q = q - 2 + 1 + 1 by omega,
      List.range'_succ, List.range'_succ]
    rfl
  rw [diagonalMaxPartition, hrange, List.map_cons, List.map_cons]
  congr 1
  · simp [Finset.sum_ite_eq', Finset.mem_Icc, hq]
  · congr 1
    · simp [Finset.sum_ite_eq', Finset.mem_Icc, hq]
    · rw [List.reverse_range', List.range'_eq_map_range, List.map_map]
      apply List.map_congr_left
      intro j hj
      have hs : (∑ i ∈ Finset.Icc (2 + j + 1) q, if i = 2 then k else 0) = 0 := by
        simp only [Finset.sum_ite_eq', Finset.mem_Icc]
        rw [ite_eq_right (by omega)]
      simp only [Function.comp_apply]
      rw [hs]
      omega
private theorem two_tail_min (q k : ℕ) (hq : 2 ≤ q) :
    diagonalMinPartition q (fun j => if j = 2 then k else 0) =
      (List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1] := by
  have hrange : List.range q = 0 :: 1 :: List.range' 2 (q - 2) := by
    rw [List.range_eq_range', show q = q - 2 + 1 + 1 by omega,
      List.range'_succ, List.range'_succ]
    rfl
  have hf : ((List.range' 2 (q - 2)).reverse.flatMap
      (fun j => List.replicate ((if j + 1 = 2 then k else 0) + 1) (j + 1))) =
      (List.range' 3 (q - 2)).reverse := by
    calc
      _ = (List.range' 2 (q - 2)).reverse.map (fun j => j + 1) := by
        rw [List.map_eq_flatMap]
        apply List.flatMap_congr
        intro j hj
        have hj' := List.mem_range'_1.mp (List.mem_reverse.mp hj)
        simp only [ite_eq_right (show j + 1 ≠ 2 by omega), Nat.zero_add, List.replicate_one]
      _ = _ := by
        rw [List.map_reverse, List.range'_eq_map_range, List.map_map,
          List.range'_eq_map_range]
        congr 2
        funext j
        simp only [Function.comp_apply]
        omega
  rw [diagonalMinPartition, hrange, List.reverse_cons, List.reverse_cons,
    List.flatMap_append, List.flatMap_append, hf]
  simp [List.append_assoc]
private theorem three_family_class {n : ℕ} (p : Nat.Partition n) (q k : ℕ)
    (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hd : diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate k 2))
    (hc : (diagonalClass p).card = 3) :
    n = (q + 1).choose 2 + 2 * k ∧
      (diagonalClass p).image (·.parts) =
        {(([q + k, q - 1 + k] ++ (List.range' 1 (q - 2)).reverse : List ℕ) : Multiset ℕ),
          (((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1] : List ℕ) :
            Multiset ℕ),
          (((q + k) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (k + 1) 1) : List ℕ) :
            Multiset ℕ)} := by
  classical
  have hsum := size_of_sequence p _ hd
  have hsize := hsum
  rw [List.sum_append, staircase_sum_choose q (by omega), List.sum_replicate,
    smul_eq_mul, Nat.mul_comm k 2] at hsize
  let s (j : ℕ) := if j = 2 then k else 0
  have hbase : (q + 1).choose 2 = q * (q + 1) / 2 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel, Nat.mul_comm]
  have hspec := diagonalMaxPartition_spec n q (by omega) s (by
    simp only [s, mul_ite, Nat.mul_zero]
    rw [Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by decide, hq⟩)]
    rw [← hbase, ← hsize])
  let a : Nat.Partition n :=
    ⟨(diagonalMaxPartition q s : Multiset ℕ),
      by intro x hx; exact diagonalMaxPartition_pos q s x (Multiset.mem_coe.mp hx),
      by simpa only [Multiset.sum_coe] using hspec.1.1⟩
  have hm := (diagonalSequence_max_eq_min_and_multiset q s).2.2
  rw [two_tail_normal q k hq] at hm
  let b : Nat.Partition n :=
    ⟨(diagonalMinPartition q s : Multiset ℕ), by
      intro x hx
      rw [two_tail_min q k hq] at hx
      simp only [Multiset.mem_coe, List.mem_append, List.mem_reverse, List.mem_range'_1,
        List.mem_replicate, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx <;> omega,
      by rw [← hm, Multiset.sum_coe]; exact hsum.symm⟩
  let μ := crossDiagram q k
  have hμsize := size_of_sequence (μ.toPartition rfl) _ (cross_diagonal q k hq rfl)
  have hμn : μ.card = n := hμsize.trans hsum.symm
  let c : Nat.Partition n := μ.toPartition hμn
  have ha : a ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    change diagonalSequence ↑(diagonalMaxPartition q s) = diagonalSequence p.parts
    rw [hd, ← two_tail_normal q k hq]
    exact (diagonalSequence_max_eq_min_and_multiset q s).1.trans
      (diagonalSequence_max_eq_min_and_multiset q s).2.1
  have hb : b ∈ diagonalClass p := by
    apply mem_diagonalClass_iff.mpr
    change diagonalSequence ↑(diagonalMinPartition q s) = diagonalSequence p.parts
    rw [hd, ← two_tail_normal q k hq]
    exact (diagonalSequence_max_eq_min_and_multiset q s).2.1
  have hcmem : c ∈ diagonalClass p :=
    mem_diagonalClass_iff.mpr ((cross_diagonal q k hq hμn).trans hd.symm)
  have hab : a ≠ b := by
    intro heq
    have hcard := congrArg (fun p : Nat.Partition n => p.parts.card) heq
    change (diagonalMaxPartition q s).length = (diagonalMinPartition q s).length at hcard
    rw [two_tail_min q k hq] at hcard
    simp only [diagonalMaxPartition, List.length_map, List.length_range, List.length_append,
      List.length_reverse, List.length_range', List.length_replicate,
      List.length_singleton] at hcard
    omega
  have hac : a ≠ c := by
    intro heq
    have hcard := congrArg (fun p : Nat.Partition n => p.parts.card) heq
    change (diagonalMaxPartition q s).length = μ.rowLens.length at hcard
    rw [cross_rowLens q k hq] at hcard
    simp only [diagonalMaxPartition, List.length_map, List.length_range, List.length_cons,
      List.length_append, List.length_reverse, List.length_range', List.length_replicate] at hcard
    omega
  have hbc : b ≠ c := by
    intro heq
    have hp := congrArg Nat.Partition.parts heq
    have hmem : q + k ∈ c.parts := by
      change q + k ∈ (μ.rowLens : Multiset ℕ)
      rw [cross_rowLens q k hq]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    rw [← hp] at hmem
    change q + k ∈ (diagonalMinPartition q s : Multiset ℕ) at hmem
    rw [two_tail_min q k hq] at hmem
    simp only [Multiset.mem_coe, List.mem_append, List.mem_reverse, List.mem_range'_1,
      List.mem_replicate, List.mem_singleton] at hmem
    rcases hmem with (hmem | hmem) | hmem <;> omega
  have hclass : {a, b, c} = diagonalClass p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hcmem
    · rw [hc]
      simp [hab, hac, hbc]
  refine ⟨hsize, ?_⟩
  rw [← hclass, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  change ({(diagonalMaxPartition q s : Multiset ℕ), (diagonalMinPartition q s : Multiset ℕ),
    (μ.rowLens : Multiset ℕ)} : Finset (Multiset ℕ)) = _
  rw [two_tail_max q k hq, two_tail_min q k hq, cross_rowLens q k hq]

/-- **Diagonal classes of size at most three.** Let $\alpha$ be a partition of $n \ge 1$, let
$d = \delta(\alpha)$ be its diagonal sequence, written without its trailing zeros, and let
$[\alpha]$ be the set of partitions of $n$ with diagonal sequence $d$, each written by its parts
in decreasing order. Here $v^{(r)}$ means $r$ copies of $v$, and a run $a, a - 1, \dots, b$ with
$a < b$ is empty.
(1) If $|[\alpha]| = 1$, then there is $q \ge 1$ with $n = \binom{q+1}{2}$,
$d = (1, 2, \dots, q)$ and $[\alpha] = \{(q, q - 1, \dots, 1)\}$.
(2) If $|[\alpha]| = 2$, then either there are $q \ge 1$ and $k \ge 2$ with
$n = \binom{q+1}{2} + k$, $d = (1, 2, \dots, q, 1^{(k)})$ and
$[\alpha] = \{(q + k, q - 1, \dots, 1), (q, q - 1, \dots, 1, 1^{(k)})\}$, or $n = 2$,
$d = (1, 1)$ and $[\alpha] = \{(2), (1, 1)\}$.
(3) If $|[\alpha]| = 3$, then either there are $q \ge 2$ and $k \ge 2$ with
$n = \binom{q+1}{2} + 2k$, $d = (1, 2, \dots, q, 2^{(k)})$ and $[\alpha] = \{(q + k, q - 1 + k,
q - 2, \dots, 1), (q, q - 1, \dots, 3, 2^{(k+1)}, 1), (q + k, q - 1, \dots, 2, 1^{(k+1)})\}$, or
$d = (1, 2, 1)$ and $[\alpha] = \{(3, 1), (2, 2), (2, 1, 1)\}$, or $d = (1, 2, 2)$ and
$[\alpha] = \{(3, 2), (3, 1, 1), (2, 2, 1)\}$.

Part (4) of the corollary, on classes of size $4$, is false as printed and is not included.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 7 (1)–(3). -/
public theorem diagonalClass_classification_card_le_three {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) :
    ((diagonalClass p).card = 1 →
      ∃ q, 1 ≤ q ∧ n = (q + 1).choose 2 ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q) ∧
        (diagonalClass p).image (·.parts) = {(((List.range' 1 q).reverse : List ℕ) : Multiset ℕ)}) ∧
    ((diagonalClass p).card = 2 →
      (∃ q k, 1 ≤ q ∧ 2 ≤ k ∧ n = (q + 1).choose 2 + k ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate k 1) ∧
        (diagonalClass p).image (·.parts) =
          {(((q + k) :: (List.range' 1 (q - 1)).reverse : List ℕ) : Multiset ℕ),
            (((List.range' 1 q).reverse ++ List.replicate k 1 : List ℕ) : Multiset ℕ)}) ∨
      (n = 2 ∧ diagonalSequence p.parts = diagonalOfList [1, 1] ∧
        (diagonalClass p).image (·.parts) = {{2}, {1, 1}})) ∧
    ((diagonalClass p).card = 3 →
      (∃ q k, 2 ≤ q ∧ 2 ≤ k ∧ n = (q + 1).choose 2 + 2 * k ∧
        diagonalSequence p.parts = diagonalOfList (List.range' 1 q ++ List.replicate k 2) ∧
        (diagonalClass p).image (·.parts) =
          {(([q + k, q - 1 + k] ++ (List.range' 1 (q - 2)).reverse : List ℕ) : Multiset ℕ),
            (((List.range' 3 (q - 2)).reverse ++ List.replicate (k + 1) 2 ++ [1] : List ℕ) :
              Multiset ℕ),
            (((q + k) :: ((List.range' 2 (q - 2)).reverse ++ List.replicate (k + 1) 1) :
              List ℕ) : Multiset ℕ)}) ∨
      (diagonalSequence p.parts = diagonalOfList [1, 2, 1] ∧
        (diagonalClass p).image (·.parts) = {{3, 1}, {2, 2}, {2, 1, 1}}) ∨
      (diagonalSequence p.parts = diagonalOfList [1, 2, 2] ∧
        (diagonalClass p).image (·.parts) = {{3, 2}, {3, 1, 1}, {2, 2, 1}}))
    := by
  refine ⟨singleton_classification hn p, ?_, ?_⟩
  · intro hc
    rcases double_sequence_classification hn p hc with ⟨q, k, hq, hk, hd⟩ | hd
    · obtain ⟨hsize, hclass⟩ := two_family_class p q k hq hk hd hc
      exact Or.inl ⟨q, k, hq, hk, hsize, hd, hclass⟩
    · obtain ⟨hsize, hclass⟩ := exceptional_two_class p hd hc
      exact Or.inr ⟨hsize, hd, hclass⟩
  · intro hc
    rcases triple_sequence_classification hn p hc with ⟨q, k, hq, hk, hd⟩ | hd | hd
    · obtain ⟨hsize, hclass⟩ := three_family_class p q k hq hk hd hc
      exact Or.inl ⟨q, k, hq, hk, hsize, hd, hclass⟩
    · exact Or.inr (Or.inl ⟨hd, (exceptional_three_one_class p hd hc).2⟩)
    · exact Or.inr (Or.inr ⟨hd, (exceptional_three_two_class p hd hc).2⟩)


end MetaMathlibExt
