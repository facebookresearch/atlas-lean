/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalMaxPartitionSpec

/-!
# Truncating the staircase of a diagonal sequence

For a diagonal normal form whose multiplicities vanish above height `k` with `s k ≥ 2`,
the diagonal class has the same size as the class of the normal form truncated to
staircase height `k`. Both counts are the binomial product for the drops of the diagonal
sequence: the two sequences agree after the staircase, and the remaining first factors
are `1`.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
  INTEGERS 25 (2025), Article A60 (arXiv:2412.06856), Corollary 6 (4).
-/

namespace MetaMathlibExt

open Finset

-- Tail of a diagonal normal form after its staircase `1, …, q`.
private def normalTail (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (diagonalNormalForm q s).drop q

-- The tail is `s (j + 1)` copies of `j + 1` for `j = q - 1, …, 0`.
private theorem normalTail_eq (q : ℕ) (s : ℕ → ℕ) :
    normalTail q s =
      (List.range q).reverse.flatMap fun j => List.replicate (s (j + 1)) (j + 1) := by
  simp [normalTail, diagonalNormalForm]

-- The normal form is the staircase followed by its tail.
private theorem diagonalNormalForm_eq (q : ℕ) (s : ℕ → ℕ) :
    diagonalNormalForm q s = List.range' 1 q ++ normalTail q s := by
  rw [normalTail_eq]
  rfl

-- Splitting off the top block of the tail.
private theorem normalTail_succ (q : ℕ) (s : ℕ → ℕ) :
    normalTail (q + 1) s =
      List.replicate (s (q + 1)) (q + 1) ++ normalTail q s := by
  have hr : List.range (q + 1) = List.range q ++ [q] := List.range_succ
  simp only [normalTail_eq, hr, List.reverse_append, List.reverse_singleton,
    List.cons_append, List.nil_append, List.flatMap_cons]

-- Vanishing multiplicities above `k` leave the tail unchanged.
private theorem normalTail_eq_of_Ioc (k : ℕ) (s : ℕ → ℕ) {q : ℕ} (hkq : k ≤ q)
    (hs : ∀ j ∈ Finset.Ioc k q, s j = 0) :
    normalTail q s = normalTail k s := by
  revert hs
  induction q, hkq using Nat.le_induction with
  | base =>
    intro
    rfl
  | succ q hkq ih =>
    intro hs
    have h0 : s (q + 1) = 0 :=
      hs (q + 1) (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    have hsub : ∀ j ∈ Finset.Ioc k q, s j = 0 := by
      intro j hj
      obtain ⟨hkj, hjq⟩ := Finset.mem_Ioc.mp hj
      exact hs j (Finset.mem_Ioc.mpr ⟨hkj, by omega⟩)
    rw [normalTail_succ, h0, List.replicate_zero, List.nil_append]
    exact ih hsub

-- Vanishing multiplicities above `k` leave the multiplicity sum unchanged.
private theorem sum_Icc_eq_of_Ioc (k : ℕ) (s : ℕ → ℕ) {q : ℕ} (hkq : k ≤ q)
    (hs : ∀ j ∈ Finset.Ioc k q, s j = 0) :
    ∑ j ∈ Finset.Icc 1 q, s j = ∑ j ∈ Finset.Icc 1 k, s j := by
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hkq)
  intro j hj hnj
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hkj : k < j := by
    by_contra hcon
    simp only [not_lt] at hcon
    exact hnj (Finset.mem_Icc.mpr ⟨hj1, hcon⟩)
  exact hs j (Finset.mem_Ioc.mpr ⟨hkj, hj2⟩)

-- The tail length is the multiplicity sum.
private theorem length_normalTail (q : ℕ) (s : ℕ → ℕ) :
    (normalTail q s).length = ∑ j ∈ Finset.Icc 1 q, s j := by
  induction q with
  | zero =>
    simp only [normalTail_eq, List.range_zero, List.reverse_nil, List.flatMap_nil,
      List.length_nil]
    rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
  | succ q ih =>
    rw [normalTail_succ, List.length_append, List.length_replicate, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1) s]
    exact Nat.add_comm _ _

-- Length of the normal form.
private theorem length_diagonalNormalForm (q : ℕ) (s : ℕ → ℕ) :
    (diagonalNormalForm q s).length = q + ∑ j ∈ Finset.Icc 1 q, s j := by
  rw [diagonalNormalForm_eq, List.length_append, List.length_range', length_normalTail]

-- Values of the normal-form sequence past the staircase, by tail index.
private theorem diagonalOfList_normalForm_succ (m : ℕ) (s : ℕ → ℕ) (u : ℕ) (hu : m ≤ u) :
    diagonalOfList (diagonalNormalForm m s) (u + 1) = (normalTail m s).getD (u - m) 0 := by
  have hlen : (List.range' 1 m).length = m := List.length_range'
  have hle : (List.range' 1 m).length ≤ u := by
    rw [hlen]
    exact hu
  unfold diagonalOfList
  rw [List.getD_cons_succ, diagonalNormalForm_eq, List.getD_append_right _ _ _ _ hle,
    hlen]

-- Values of the normal-form sequence past the staircase, by offset.
private theorem diagonalOfList_normalForm_add (m : ℕ) (s : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) :
    diagonalOfList (diagonalNormalForm m s) (m + t) =
      (normalTail m s).getD (t - 1) 0 := by
  have h : m + t = (m + t - 1) + 1 := by omega
  rw [h, diagonalOfList_normalForm_succ m s (m + t - 1) (by omega)]
  congr 1
  omega

-- The first value past the staircase is the head of the tail.
private theorem diagonalOfList_normalForm_succ_self (m : ℕ) (s : ℕ → ℕ) :
    diagonalOfList (diagonalNormalForm m s) (m + 1) = (normalTail m s).getD 0 0 := by
  have h := diagonalOfList_normalForm_add m s 1 le_rfl
  simpa using h

-- The second value past the staircase reads the tail at index one.
private theorem diagonalOfList_normalForm_succ_succ (m : ℕ) (s : ℕ → ℕ) :
    diagonalOfList (diagonalNormalForm m s) (m + 2) = (normalTail m s).getD 1 0 := by
  have h := diagonalOfList_normalForm_add m s 2 (by omega)
  simpa using h

-- Values of the normal-form sequence on the staircase.
private theorem diagonalOfList_normalForm_stair (m : ℕ) (s : ℕ → ℕ) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ m) :
    diagonalOfList (diagonalNormalForm m s) j = j := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj1
  have hum : u < m := by omega
  have hlen : (List.range' 1 m).length = m := List.length_range'
  have hum' : u < (List.range' 1 m).length := by
    rw [hlen]
    exact hum
  unfold diagonalOfList
  rw [Nat.add_comm 1 u, List.getD_cons_succ, diagonalNormalForm_eq,
    List.getD_append _ _ _ u hum', List.getD_eq_getElem _ _ hum',
    List.getElem_range' hum']
  omega

-- Every entry of the normal form is positive.
private theorem pos_mem_diagonalNormalForm (q : ℕ) (s : ℕ → ℕ) (x : ℕ)
    (hx : x ∈ diagonalNormalForm q s) : 0 < x := by
  rw [diagonalNormalForm_eq] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hx
    omega
  · rw [normalTail_eq] at hx
    obtain ⟨j, _, hxj⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hxj
    omega

-- Reading the head of a replicated block followed by more entries.
private theorem getD_zero_replicate_append (n : ℕ) (x : ℕ) (l : List ℕ) (hn : 0 < n) :
    (List.replicate n x ++ l).getD 0 0 = x := by
  have hlen : 0 < (List.replicate n x).length := by
    rw [List.length_replicate]
    exact hn
  rw [List.getD_append _ _ _ 0 hlen, List.getD_replicate _ hn]

-- Reading the second entry of a replicated block followed by more entries.
private theorem getD_one_replicate_append (n : ℕ) (x : ℕ) (l : List ℕ) (hn : 1 < n) :
    (List.replicate n x ++ l).getD 1 0 = x := by
  have hlen : 1 < (List.replicate n x).length := by
    rw [List.length_replicate]
    exact hn
  rw [List.getD_append _ _ _ 1 hlen, List.getD_replicate _ hn]

-- The tail starts with `k` when `s k ≥ 1`.
private theorem getD_zero_normalTail (k : ℕ) (s : ℕ → ℕ) (hk : 1 ≤ k) (hsk : 1 ≤ s k) :
    (normalTail k s).getD 0 0 = k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 k'] at hsk ⊢
  rw [normalTail_succ]
  exact getD_zero_replicate_append _ _ _ (by omega)

-- The tail continues with `k` when `s k ≥ 2`.
private theorem getD_one_normalTail (k : ℕ) (s : ℕ → ℕ) (hk : 1 ≤ k) (hsk : 2 ≤ s k) :
    (normalTail k s).getD 1 0 = k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 k'] at hsk ⊢
  rw [normalTail_succ]
  exact getD_one_replicate_append _ _ _ (by omega)

-- The maximal partition as a partition of its prescribed size.
private def maxPartitionOf (m : ℕ) (hm : 0 < m) (s : ℕ → ℕ) :
    Nat.Partition (m * (m + 1) / 2 + ∑ j ∈ Finset.Icc 1 m, j * s j) := by
  obtain ⟨⟨hsum, hpos⟩, _, _, _, _⟩ := diagonalMaxPartition_spec _ m hm s rfl
  exact
    { parts := ↑(diagonalMaxPartition m s)
      parts_pos := fun hx => hpos _ (Multiset.mem_coe.mp hx)
      parts_sum := by
        rw [Multiset.sum_coe]
        exact hsum }

-- The maximal partition has the prescribed normal-form diagonal sequence.
private theorem diagonalSequence_maxPartitionOf (m : ℕ) (hm : 0 < m) (s : ℕ → ℕ) :
    diagonalSequence (maxPartitionOf m hm s).parts =
      diagonalOfList (diagonalNormalForm m s) := by
  obtain ⟨⟨_, _⟩, _, hdiag, _, _⟩ := diagonalMaxPartition_spec _ m hm s rfl
  exact hdiag

-- The class of the normal form is the diagonal class of the maximal partition.
private theorem diagonalClassOf_eq_diagonalClass (m : ℕ) (hm : 0 < m) (s : ℕ → ℕ) :
    diagonalClassOf (m * (m + 1) / 2 + ∑ j ∈ Finset.Icc 1 m, j * s j)
        (diagonalOfList (diagonalNormalForm m s)) =
      diagonalClass (maxPartitionOf m hm s) := by
  rw [← diagonalSequence_maxPartitionOf m hm s]
  rfl

/-- **Truncating the staircase of a diagonal sequence.** For $m \ge 0$ and a sequence
$s = (s_1, s_2, \dots)$ of natural numbers, let $d(m, s)$ be the sequence
$(1, 2, \dots, m, m^{(s_m)}, (m-1)^{(s_{m-1})}, \dots, 1^{(s_1)})$ followed by zeros, where
$v^{(r)}$ means $r$ copies of $v$, and let $n(m, s) = m(m+1)/2 + \sum_{j=1}^{m} j s_j$. Let
$1 \le k < q$ with $s_k \ge 2$ and $s_j = 0$ for all $k < j \le q$. Then the number of partitions
of $n(q, s)$ with diagonal sequence $d(q, s)$ equals the number of partitions of $n(k, s)$ with
diagonal sequence $d(k, s)$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 6 (4). -/
public theorem card_diagonalClassOf_truncate (q k : ℕ) (s : ℕ → ℕ) (hk : 1 ≤ k)
    (hkq : k < q) (hsk : 2 ≤ s k) (hs : ∀ j ∈ Finset.Ioc k q, s j = 0) :
    (diagonalClassOf (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * s j)
        (diagonalOfList (diagonalNormalForm q s))).card =
      (diagonalClassOf (k * (k + 1) / 2 + ∑ j ∈ Finset.Icc 1 k, j * s j)
        (diagonalOfList (diagonalNormalForm k s))).card := by
  have hq1 : 1 ≤ q := by omega
  have hqq : 0 < q := by omega
  have htail : normalTail q s = normalTail k s :=
    normalTail_eq_of_Ioc k s hkq.le hs
  have hSsum : ∑ j ∈ Finset.Icc 1 q, s j = ∑ j ∈ Finset.Icc 1 k, s j :=
    sum_Icc_eq_of_Ioc k s hkq.le hs
  have hlen_q : (diagonalNormalForm q s).length = q + ∑ j ∈ Finset.Icc 1 k, s j := by
    rw [length_diagonalNormalForm, hSsum]
  have hlen_k : (diagonalNormalForm k s).length = k + ∑ j ∈ Finset.Icc 1 k, s j :=
    length_diagonalNormalForm k s
  have hdq := diagonalSequence_maxPartitionOf q hqq s
  have hdk := diagonalSequence_maxPartitionOf k hk s
  have hstair_q :
      ∀ j ∈ Finset.Icc 1 q, diagonalSequence (maxPartitionOf q hqq s).parts j = j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    rw [hdq]
    exact diagonalOfList_normalForm_stair q s j hj1 hj2
  have hstair_k :
      ∀ j ∈ Finset.Icc 1 k, diagonalSequence (maxPartitionOf k hk s).parts j = j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    rw [hdk]
    exact diagonalOfList_normalForm_stair k s j hj1 hj2
  have hq1v : diagonalOfList (diagonalNormalForm q s) (q + 1) = k := by
    rw [diagonalOfList_normalForm_succ_self, htail]
    exact getD_zero_normalTail k s hk (by omega)
  have hk1v : diagonalOfList (diagonalNormalForm k s) (k + 1) = k := by
    rw [diagonalOfList_normalForm_succ_self]
    exact getD_zero_normalTail k s hk (by omega)
  have hnext_q : diagonalSequence (maxPartitionOf q hqq s).parts (q + 1) ≠ q + 1 := by
    rw [hdq, hq1v]
    omega
  have hnext_k : diagonalSequence (maxPartitionOf k hk s).parts (k + 1) ≠ k + 1 := by
    rw [hdk, hk1v]
    omega
  have hlast_q :
      diagonalSequence (maxPartitionOf q hqq s).parts (diagonalNormalForm q s).length ≠ 0 := by
    rw [hdq]
    unfold diagonalOfList
    have hL : 1 ≤ (diagonalNormalForm q s).length := by
      rw [hlen_q]
      omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hL
    rw [hu, Nat.add_comm 1 u, List.getD_cons_succ]
    have hu' : u < (diagonalNormalForm q s).length := by omega
    rw [List.getD_eq_getElem _ _ hu']
    have hmem := List.getElem_mem hu'
    have hpos := pos_mem_diagonalNormalForm q s _ hmem
    omega
  have hlast_k :
      diagonalSequence (maxPartitionOf k hk s).parts (diagonalNormalForm k s).length ≠ 0 := by
    rw [hdk]
    unfold diagonalOfList
    have hL : 1 ≤ (diagonalNormalForm k s).length := by
      rw [hlen_k]
      omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hL
    rw [hu, Nat.add_comm 1 u, List.getD_cons_succ]
    have hu' : u < (diagonalNormalForm k s).length := by omega
    rw [List.getD_eq_getElem _ _ hu']
    have hmem := List.getElem_mem hu'
    have hpos := pos_mem_diagonalNormalForm k s _ hmem
    omega
  have hend_q :
      diagonalSequence (maxPartitionOf q hqq s).parts ((diagonalNormalForm q s).length + 1) =
        0 := by
    rw [hdq]
    unfold diagonalOfList
    rw [List.getD_cons_succ]
    exact List.getD_eq_default _ _ le_rfl
  have hend_k :
      diagonalSequence (maxPartitionOf k hk s).parts ((diagonalNormalForm k s).length + 1) =
        0 := by
    rw [hdk]
    unfold diagonalOfList
    rw [List.getD_cons_succ]
    exact List.getD_eq_default _ _ le_rfl
  rw [diagonalClassOf_eq_diagonalClass q hqq s, diagonalClassOf_eq_diagonalClass k hk s,
    card_diagonalClass_eq_prod_choose _ q _ hstair_q hnext_q hlast_q hend_q,
    card_diagonalClass_eq_prod_choose _ k _ hstair_k hnext_k hlast_k hend_k, hdq, hdk,
    hlen_q, hlen_k, Finset.prod_Ico_eq_prod_range _ q _,
    Finset.prod_Ico_eq_prod_range _ k _]
  have e1 : q + ∑ j ∈ Finset.Icc 1 k, s j - q = ∑ j ∈ Finset.Icc 1 k, s j := by omega
  have e2 : k + ∑ j ∈ Finset.Icc 1 k, s j - k = ∑ j ∈ Finset.Icc 1 k, s j := by omega
  rw [e1, e2]
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.add_zero]
    have hq2v : diagonalOfList (diagonalNormalForm q s) (q + 2) = k := by
      rw [diagonalOfList_normalForm_succ_succ, htail]
      exact getD_one_normalTail k s hk hsk
    have hk2v : diagonalOfList (diagonalNormalForm k s) (k + 2) = k := by
      rw [diagonalOfList_normalForm_succ_succ]
      exact getD_one_normalTail k s hk hsk
    have hqqv : diagonalOfList (diagonalNormalForm q s) q = q :=
      diagonalOfList_normalForm_stair q s q hq1 le_rfl
    have hkkv : diagonalOfList (diagonalNormalForm k s) k = k :=
      diagonalOfList_normalForm_stair k s k hk le_rfl
    rw [hqqv, hq1v, hq2v, hkkv, hk1v, hk2v]
    simp only [Nat.sub_self, Nat.add_zero, Nat.zero_add, Nat.choose_self]
  · have ht1 : 1 ≤ t := by omega
    have e1' : diagonalOfList (diagonalNormalForm q s) (q + t) =
        diagonalOfList (diagonalNormalForm k s) (k + t) := by
      rw [diagonalOfList_normalForm_add q s t ht1,
        diagonalOfList_normalForm_add k s t ht1, htail]
    have e2' : diagonalOfList (diagonalNormalForm q s) (q + t + 1) =
        diagonalOfList (diagonalNormalForm k s) (k + t + 1) := by
      have h1 : q + t + 1 = q + (t + 1) := by omega
      have h2 : k + t + 1 = k + (t + 1) := by omega
      rw [h1, h2, diagonalOfList_normalForm_add q s (t + 1) (by omega),
        diagonalOfList_normalForm_add k s (t + 1) (by omega), htail]
    have e3' : diagonalOfList (diagonalNormalForm q s) (q + t + 2) =
        diagonalOfList (diagonalNormalForm k s) (k + t + 2) := by
      have h1 : q + t + 2 = q + (t + 2) := by omega
      have h2 : k + t + 2 = k + (t + 2) := by omega
      rw [h1, h2, diagonalOfList_normalForm_add q s (t + 2) (by omega),
        diagonalOfList_normalForm_add k s (t + 2) (by omega), htail]
    rw [e1', e2', e3']

end MetaMathlibExt
