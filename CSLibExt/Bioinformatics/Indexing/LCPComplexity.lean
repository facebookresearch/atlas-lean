/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SuffixArraySearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Defs

/-!
# Substring complexity from adjacent suffixes

Phan, Gao, Tran and Vo, *How genome complexity can explain the difficulty of aligning reads to
genomes* (2015), Lemmas 1–3, count nonempty substrings and the positions occupied by repeated
words of a fixed length. Occurrences may overlap. The suffix array has one row per nonempty
suffix; its LCP array has one entry per **edge**, with no initial or final sentinel.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.LCPComplexity

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Bioinformatics.Indexing.SuffixArraySearch

variable {α : Type*}

/-- Number of text positions starting with `p`, including overlapping matches. The empty
pattern occurs at the `n + 1` boundaries; it is not counted in substring complexity. -/
def occurrenceCount [DecidableEq α] (s p : List α) : ℕ :=
  ((List.range (s.length + 1)).filter fun i => p.isPrefixOf (s.drop i)).length

private def prefixes [DecidableEq α] (lo hi : ℕ) (x : List α) : Finset (List α) :=
  (Finset.Ioc lo (min hi x.length)).image fun q => x.take q

private theorem mem_prefixes [DecidableEq α] {lo hi : ℕ} {x p : List α} :
    p ∈ prefixes lo hi x ↔ lo < p.length ∧ p.length ≤ hi ∧ p <+: x := by
  constructor
  · simp only [prefixes, Finset.mem_image, Finset.mem_Ioc]
    rintro ⟨q, ⟨hl, hu⟩, rfl⟩
    rw [List.length_take, Nat.min_eq_left (by omega)]
    exact ⟨hl, by omega, List.take_prefix _ _⟩
  · rintro ⟨hl, hu, hp⟩
    exact Finset.mem_image.mpr ⟨p.length, Finset.mem_Ioc.mpr ⟨hl, le_min hu hp.length_le⟩,
      (List.prefix_iff_eq_take.mp hp).symm⟩

private theorem card_prefixes [DecidableEq α] (lo hi : ℕ) (x : List α) :
    (prefixes lo hi x).card = min hi x.length - lo := by
  unfold prefixes
  rw [Finset.card_image_of_injOn, Nat.card_Ioc]
  intro a ha b hb he
  have h := congrArg List.length he
  simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb
  simp only [List.length_take] at h
  omega

private def wordsAt [DecidableEq α] (s : List α) (lo hi : ℕ) (indices : List ℕ) :=
  indices.toFinset.biUnion fun i => prefixes lo hi (suffix s i)

/-- Distinct substring values with lengths in `(lo, hi]`, enumerated by text position, without
sorting suffixes. In particular `(0, n]` counts every nonempty value once. -/
def substrings [DecidableEq α] (s : List α) (lo hi : ℕ) : Finset (List α) :=
  (List.range s.length).toFinset.biUnion fun i =>
    (Finset.Ioc lo (min hi (suffix s i).length)).image fun q => (suffix s i).take q

private theorem wordsAt_cons [DecidableEq α] (s : List α) (lo hi i : ℕ) (is : List ℕ) :
    wordsAt s lo hi (i :: is) = prefixes lo hi (suffix s i) ∪ wordsAt s lo hi is := by
  ext p
  simp [wordsAt]

/-- A value is counted precisely when it has the requested length and a genuine text occurrence. -/
theorem mem_substrings [DecidableEq α] (s p : List α) (lo hi : ℕ) :
    p ∈ substrings s lo hi ↔ lo < p.length ∧ p.length ≤ hi ∧ 0 < occurrenceCount s p := by
  change p ∈ wordsAt s lo hi (List.range s.length) ↔ _
  simp only [wordsAt, Finset.mem_biUnion, List.mem_toFinset, List.mem_range, mem_prefixes,
    occurrenceCount, List.length_pos_iff_exists_mem, List.mem_filter, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i, hi', hl, hu, hp⟩
    exact ⟨hl, hu, i, by omega, hp⟩
  · rintro ⟨hl, hu, i, hi', hp⟩
    have hlen := hp.length_le
    rw [List.length_drop] at hlen
    exact ⟨i, by omega, hl, hu, hp⟩

private theorem overlap [LinearOrder α] (s : List α) (lo hi i j : ℕ) (js : List ℕ)
    (hs : ((i :: j :: js).map (suffix s)).Pairwise (· ≤ ·)) :
    prefixes lo hi (suffix s i) ∩ wordsAt s lo hi (j :: js) =
      prefixes lo (min hi (lcp (suffix s i) (suffix s j))) (suffix s i) := by
  obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hs
  ext p
  simp only [Finset.mem_inter, wordsAt, Finset.mem_biUnion, List.mem_toFinset, mem_prefixes]
  constructor
  · rintro ⟨⟨hl, hu, hp⟩, t, ht, _, _, hpt⟩
    have hle : suffix s j ≤ suffix s t := by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact (List.pairwise_cons.mp h₂).1 _ (List.mem_map_of_mem ht)
    have hpj := prefix_of_le_of_le (h₁ _ (by simp)) hle hp hpt
    have hd := le_lcp_iff.mpr ⟨le_min hp.length_le hpj.length_le,
      (List.prefix_iff_eq_take.mp hp).symm.trans (List.prefix_iff_eq_take.mp hpj)⟩
    exact ⟨hl, le_min hu hd, hp⟩
  · rintro ⟨hl, hu, hp⟩
    have hd := le_lcp_iff.mp (min_le_right _ _ |>.trans' hu)
    exact ⟨⟨hl, by omega, hp⟩, j, List.mem_cons_self, hl, by omega,
      List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp hp).trans hd.2)⟩

private def width (lo hi n : ℕ) := min hi n - lo

private theorem count_balance [LinearOrder α] (s : List α) (lo hi : ℕ) (is : List ℕ)
    (hs : (is.map (suffix s)).Pairwise (· ≤ ·)) :
    (wordsAt s lo hi is).card + ((adjLcp s is).map (width lo hi)).sum =
      (is.map fun i => width lo hi (s.length - i)).sum := by
  induction is with
  | nil => simp [wordsAt, adjLcp]
  | cons i is ih =>
    cases is with
    | nil => simp [wordsAt, adjLcp, card_prefixes, width]
    | cons j js =>
      have h := Finset.card_union_add_card_inter (prefixes lo hi (suffix s i))
        (wordsAt s lo hi (j :: js))
      rw [overlap s lo hi i j js hs, card_prefixes, card_prefixes] at h
      have hb := lcp_le_left (suffix s i) (suffix s j)
      have he : min (min hi (lcp (suffix s i) (suffix s j))) (suffix s i).length =
          min hi (lcp (suffix s i) (suffix s j)) := by omega
      rw [he, suffix_length] at h
      have ht := ih (List.pairwise_cons.mp hs).2
      rw [wordsAt_cons]
      simp only [adjLcp, List.map_cons, List.sum_cons] at ⊢
      simp only [List.map_cons, List.sum_cons] at ht
      unfold width at *
      omega

private theorem sa_words [LinearOrder α] (s : List α) (lo hi : ℕ) :
    wordsAt s lo hi (suffixArray s) = substrings s lo hi := by
  change wordsAt s lo hi _ = wordsAt s lo hi _
  ext p
  simp only [wordsAt, Finset.mem_biUnion, List.mem_toFinset, mem_suffixArray_iff, List.mem_range]

private theorem triangular (n : ℕ) :
    ((List.range n).map fun i => n - i).sum * 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.sub_zero, List.sum_cons, Nat.add_mul]
    simpa [Function.comp_def, Nat.mul_succ, Nat.succ_mul, Nat.mul_two, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using congrArg (fun t => (n + 1) * 2 + t) ih

/-- Lemma 1: deleting one duplicate for each nonempty common prefix of adjacent suffixes
leaves exactly the distinct nonempty substrings. -/
theorem distinct_substrings_eq [LinearOrder α] (s : List α) :
    (substrings s 0 s.length).card = s.length * (s.length + 1) / 2 - (lcpArray s).sum := by
  have h := count_balance s 0 s.length _ (pairwise_suffix_suffixArray s)
  rw [sa_words, ← lcpArray] at h
  have hed : (lcpArray s).map (width 0 s.length) = lcpArray s := by
    conv_rhs => rw [← List.map_id (l := lcpArray s)]
    exact List.map_congr_left fun q hq => by simp [width, le_of_mem_lcpArray hq]
  rw [hed, ((suffixArray_perm s).map _).sum_eq] at h
  simp only [width, Nat.min_eq_right (Nat.sub_le _ _), Nat.sub_zero] at h
  have ht := triangular s.length
  omega

/-- One left-to-right row scan. Rows consume a start and an incoming LCP length together;
`0 :: edges` supplies the virtual incoming edge for the first row. The second result counts
exactly the visited rows (not machine instructions). -/
def distinctScan (n k : ℕ) : List ℕ → List ℕ → ℕ × ℕ
  | i :: is, d :: ds =>
    let t := distinctScan n k is ds
    ((if d < k ∧ k ≤ n - i then 1 else 0) + t.1, 1 + t.2)
  | _, _ => (0, 0)

/-- Exact number of row visits, also for unequal input lengths. -/
theorem distinctScan_steps (n k : ℕ) (is ds : List ℕ) :
    (distinctScan n k is ds).2 = min is.length ds.length := by
  induction is generalizing ds with
  | nil => cases ds <;> simp [distinctScan]
  | cons i is ih => cases ds <;> simp [distinctScan, ih, Nat.add_comm]

private theorem scan_balance (n k : ℕ) (is ds : List ℕ) (h : is.length = ds.length)
    (bounded : ∀ i d, (i, d) ∈ is.zip ds → d ≤ n - i) :
    (distinctScan n k is ds).1 + (ds.map (width (k - 1) k)).sum =
      (is.map fun i => width (k - 1) k (n - i)).sum := by
  induction is generalizing ds with
  | nil => cases ds <;> simp_all [distinctScan]
  | cons i is ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      have hb := bounded i d (by simp)
      have ht := ih ds (by simpa using h) (fun x y hm => bounded x y (by simp [hm]))
      simp only [distinctScan, List.map_cons, List.sum_cons]
      unfold width at *
      split <;> omega

private theorem edges_fit {α : Type*} [DecidableEq α] (s : List α) (is : List ℕ) (a : ℕ)
    (ha : ∀ i ∈ is.head?, a ≤ s.length - i) :
    ∀ i d, (i, d) ∈ is.zip (a :: adjLcp s is) → d ≤ s.length - i := by
  induction is generalizing a with
  | nil => simp
  | cons x xs ih =>
    intro i d hm
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ha i (by simp)
    · cases xs with
      | nil => simp at hm
      | cons y ys =>
        apply ih (lcp (suffix s x) (suffix s y)) _ i d hm
        simpa using lcp_le_right (suffix s x) (suffix s y)

/-- Lemma 2: count a row only if it fits a full `k` letters and its incoming LCP is below `k`.
At `k = 0` both sides are zero by the nonempty-word convention. -/
theorem distinct_kmers_eq [LinearOrder α] (s : List α) (k : ℕ) :
    (substrings s (k - 1) k).card =
      (distinctScan s.length k (suffixArray s) (0 :: lcpArray s)).1 := by
  have h := count_balance s (k - 1) k _ (pairwise_suffix_suffixArray s)
  rw [sa_words, ← lcpArray] at h
  cases hs : suffixArray s with
  | nil =>
    simpa [lcpArray, hs, adjLcp, distinctScan] using h
  | cons i is =>
    have hb := scan_balance s.length k (suffixArray s) (0 :: lcpArray s) (by
      simp only [List.length_cons, lcpArray_length, suffixArray_length]
      have hx := suffixArray_length s
      rw [hs, List.length_cons] at hx
      omega) (edges_fit s _ 0 (by simp))
    change (distinctScan _ _ _ _).1 + (width (k - 1) k 0 + _) = _ at hb
    rw [show width (k - 1) k 0 = 0 by simp [width], Nat.zero_add] at hb
    rw [← hs]
    exact Nat.add_right_cancel (h.trans hb.symm)

/-- Total number of positions occupied by repeated length-`k` words. Each distinct word
with at least two occurrences contributes its full multiplicity, not one or one fewer. -/
def repeatedPositions [DecidableEq α] (s : List α) (k : ℕ) : ℕ :=
  ∑ p ∈ substrings s (k - 1) k, if 1 < occurrenceCount s p then occurrenceCount s p else 0

private def freq [DecidableEq α] (s p : List α) (is : List ℕ) :=
  is.countP fun i => p.isPrefixOf (suffix s i)

private theorem freq_sa [LinearOrder α] (s p : List α) (hp : p ≠ []) :
    freq s p (suffixArray s) = occurrenceCount s p := by
  unfold freq occurrenceCount
  rw [(suffixArray_perm s).countP_eq, ← List.countP_eq_length_filter, List.range_succ]
  simp [suffix, List.countP_append, hp]

private theorem freq_head [LinearOrder α] (s p : List α) (x y : ℕ) (ys : List ℕ)
    (hs : ((x :: y :: ys).map (suffix s)).Pairwise (· ≤ ·)) (hx : p <+: suffix s x) :
    0 < freq s p (y :: ys) ↔ p <+: suffix s y := by
  rw [freq, List.countP_pos_iff]
  simp only [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht, ht'⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ht'
    · obtain ⟨h, h'⟩ := List.pairwise_cons.mp hs
      exact prefix_of_le_of_le (h _ (by simp))
        ((List.pairwise_cons.mp h').1 _ (List.mem_map_of_mem ht)) hx ht'
  · exact fun hy => ⟨y, List.mem_cons_self, hy⟩

private theorem edge_iff [DecidableEq α] {x y p : List α} (hx : p <+: x) :
    p.length ≤ lcp x y ↔ p <+: y := by
  rw [le_lcp_iff]
  constructor
  · intro h
    exact List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp hx).trans h.2)
  · intro hy
    exact ⟨le_min hx.length_le hy.length_le,
      (List.prefix_iff_eq_take.mp hx).symm.trans (List.prefix_iff_eq_take.mp hy)⟩

private def bonus (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => if 0 < k ∧ k ≤ d then (if k ≤ ds.headD 0 then 1 else 2) else 0

private def weight (c : ℕ) := if 1 < c then c else 0

private def increment (c : ℕ) := if c = 0 then 0 else if c = 1 then 2 else 1

private theorem weight_succ (c : ℕ) : weight (c + 1) = weight c + increment c := by
  simp only [weight, increment]; split_ifs <;> omega

private theorem increment_eq [LinearOrder α] (s p : List α) (i : ℕ) (is : List ℕ)
    (hs : ((i :: is).map (suffix s)).Pairwise (· ≤ ·))
    (hk : 0 < p.length) (hp : p <+: suffix s i) :
    increment (freq s p is) = bonus p.length (adjLcp s (i :: is)) := by
  cases is with
  | nil => simp [freq, increment, bonus, adjLcp]
  | cons j js =>
    have h₁ := (freq_head s p i j js hs hp).trans (edge_iff hp).symm
    by_cases hd : p.length ≤ lcp (suffix s i) (suffix s j)
    · have hj := (edge_iff hp).mp hd
      have hc : freq s p (j :: js) = freq s p js + 1 := by
        simp [freq, List.isPrefixOf_iff_prefix, hj]
      cases js with
      | nil => simp [freq, increment, adjLcp, bonus, hd, hk, Nat.not_le.mpr hk, hj]
      | cons t ts =>
        have h₂ := (freq_head s p j t ts (List.pairwise_cons.mp hs).2 hj).trans (edge_iff hj).symm
        by_cases he : p.length ≤ lcp (suffix s j) (suffix s t)
        · have hpos := h₂.mpr he
          simp [hc, adjLcp, bonus, hk, hd, he, increment, Nat.ne_of_gt hpos]
        · have hz : freq s p (t :: ts) = 0 := by omega
          simp [hc, hz, adjLcp, bonus, hk, hd, he, increment]
    · have hc : freq s p (j :: js) = 0 := by omega
      simp [hc, increment, adjLcp, bonus, hd]

/-- Scan the LCP edges with `r` high edges already pending. Each low edge or the end closes
one maximal nonempty run, contributing its edge count plus one. Returns mass and edge visits.
Start with `r = 0`; at `k = 0` no edge qualifies (nonempty words only). -/
def repeatScan (k : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | r, [] => (if r = 0 then 0 else r + 1, 0)
  | r, d :: ds =>
    if 0 < k ∧ k ≤ d then
      let t := repeatScan k (r + 1) ds
      (t.1, t.2 + 1)
    else
      let t := repeatScan k 0 ds
      ((if r = 0 then 0 else r + 1) + t.1, t.2 + 1)

/-- The exact cost in input edges visited, excluding construction of either index. -/
theorem repeatScan_steps (k r : ℕ) (edges : List ℕ) :
    (repeatScan k r edges).2 = edges.length := by
  induction edges generalizing r with
  | nil => rfl
  | cons d ds ih => simp only [repeatScan]; split <;> simp [ih]

/-- For `k > 0`, list the edge counts of maximal runs whose LCPs are at least `k`, in order.
`r` counts qualifying edges carried in from a preceding chunk; start at zero for a complete array.
At `k = 0` no new edge qualifies: only a nonzero carry is emitted. -/
def runLengths (k : ℕ) : ℕ → List ℕ → List ℕ
  | r, [] => if r = 0 then [] else [r]
  | r, d :: ds => if 0 < k ∧ k ≤ d then runLengths k (r + 1) ds
    else if r = 0 then runLengths k 0 ds else r :: runLengths k 0 ds

/-- Each run of `r` edges contributes `r + 1` positions, including its first row. -/
theorem repeatScan_eq_sum_runs (k r : ℕ) (ds : List ℕ) :
    (repeatScan k r ds).1 = ((runLengths k r ds).map (· + 1)).sum := by
  induction ds generalizing r with
  | nil => by_cases h : r = 0 <;> simp [repeatScan, runLengths, h]
  | cons d ds ih =>
    by_cases hd : 0 < k ∧ k ≤ d <;> by_cases hr : r = 0 <;>
      simp [repeatScan, runLengths, hd, hr, ih]

private theorem pending (k r : ℕ) (ds : List ℕ) :
    (repeatScan k (r + 1) ds).1 = (repeatScan k 0 ds).1 + r +
      (if 0 < k ∧ k ≤ ds.headD 0 then 1 else 2) := by
  induction ds generalizing r with
  | nil => simp [repeatScan, show ¬(0 < k ∧ k = 0) by omega, Nat.add_assoc]
  | cons d ds ih =>
    by_cases hd : 0 < k ∧ k ≤ d
    · have hhead : 0 < k ∧ k ≤ (d :: ds).headD 0 := hd
      rw [ite_eq_left hhead]
      simp only [repeatScan, ite_eq_left hd, Nat.zero_add]
      rw [ih (r + 1), ih 0]
      omega
    · simp [repeatScan, hd]; omega

private theorem repeatScan_cons (k d : ℕ) (ds : List ℕ) :
    (repeatScan k 0 (d :: ds)).1 = bonus k (d :: ds) + (repeatScan k 0 ds).1 := by
  by_cases hd : 0 < k ∧ k ≤ d
  · simp [repeatScan, hd, bonus, pending k 0 ds, Nat.add_comm]
  · simp [repeatScan, hd, bonus]

private theorem same_len [DecidableEq α] (s p : List α) (k : ℕ)
    (hp : p ∈ substrings s (k - 1) k) : p.length = k ∧ 0 < k := by
  have := (mem_substrings s p _ _).mp hp
  omega

private theorem increment_sum [LinearOrder α] (s : List α) (k i : ℕ) (is : List ℕ)
    (hi : i < s.length) (hs : ((i :: is).map (suffix s)).Pairwise (· ≤ ·)) :
    (∑ p ∈ substrings s (k - 1) k,
      if p <+: suffix s i then increment (freq s p is) else 0) = bonus k (adjLcp s (i :: is)) := by
  by_cases fit : 0 < k ∧ k ≤ (suffix s i).length
  · let p := (suffix s i).take k
    have hl : p.length = k := (List.length_take.trans (Nat.min_eq_left fit.2))
    have hm : p ∈ substrings s (k - 1) k := by
      change p ∈ wordsAt s _ _ _
      apply Finset.mem_biUnion.mpr
      refine ⟨i, by simpa using hi, mem_prefixes.mpr ⟨by omega, hl.le, List.take_prefix ..⟩⟩
    rw [Finset.sum_eq_single_of_mem p hm]
    · rw [ite_eq_left (List.take_prefix ..), ← hl]
      exact increment_eq s p i is hs (by omega) (List.take_prefix ..)
    · intro b hb hbp
      have hb' := (same_len s b k hb).1
      have hn : ¬b <+: suffix s i := fun h =>
        hbp (by simpa only [p, hb'] using List.prefix_iff_eq_take.mp h)
      simp [hn]
  · have hzero : bonus k (adjLcp s (i :: is)) = 0 := by
      cases is with
      | nil => rfl
      | cons j js =>
        have := lcp_le_left (suffix s i) (suffix s j)
        simp [bonus, adjLcp, show ¬(0 < k ∧ k ≤ lcp (suffix s i) (suffix s j)) by omega]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro p hp
    have := same_len s p k hp
    have hn : ¬p <+: suffix s i := fun h => fit ⟨by omega, by have := h.length_le; omega⟩
    simp [hn]

private theorem mass_eq_scan [LinearOrder α] (s : List α) (k : ℕ) (is : List ℕ)
    (hs : (is.map (suffix s)).Pairwise (· ≤ ·)) (hb : ∀ i ∈ is, i < s.length) :
    (∑ p ∈ substrings s (k - 1) k, weight (freq s p is)) = (repeatScan k 0 (adjLcp s is)).1 := by
  induction is with
  | nil => simp [freq, weight, adjLcp, repeatScan]
  | cons i is ih =>
    have he (p : List α) : weight (freq s p (i :: is)) = weight (freq s p is) +
        (if p <+: suffix s i then increment (freq s p is) else 0) := by
      by_cases hp : p <+: suffix s i <;>
        simp [freq, List.isPrefixOf_iff_prefix, hp, weight_succ]
    simp_rw [he]
    rw [Finset.sum_add_distrib, increment_sum s k i is (hb i (by simp)) hs,
      ih (List.pairwise_cons.mp hs).2 (fun j hj => hb j (by simp [hj]))]
    cases is with
    | nil => rfl
    | cons j js => rw [adjLcp, repeatScan_cons, Nat.add_comm]

/-- Lemma 3: the scan of the canonical LCP array counts overlapping occurrences of all and
only repeated `k`-mers, with multiplicity. -/
theorem repeatedPositions_eq_scan [LinearOrder α] (s : List α) (k : ℕ) :
    repeatedPositions s k = (repeatScan k 0 (lcpArray s)).1 := by
  rw [lcpArray, ← mass_eq_scan s k _ (pairwise_suffix_suffixArray s)
    (fun _ h => mem_suffixArray_iff.mp h)]
  apply Finset.sum_congr rfl
  intro p hp
  have h := same_len s p k hp
  rw [freq_sa s p (by intro he; simp [he] at h; omega)]
  rfl

/-- A maximal nonempty run with edge indices `[a, b)`. Its incident suffix rows are `[a, b]`.
Neither imaginary boundary edge is read. -/
def MaximalRun (ds : List ℕ) (k a b : ℕ) : Prop :=
  0 < k ∧ a < b ∧ b ≤ ds.length ∧ (∀ j, a ≤ j → j < b → k ≤ ds.getD j 0) ∧
    (a = 0 ∨ ds.getD (a - 1) 0 < k) ∧ (b = ds.length ∨ ds.getD b 0 < k)

private theorem adj_lookup [DecidableEq α] (s : List α) (is : List ℕ) (j : ℕ)
    (h : j + 1 < is.length) : (adjLcp s is).getD j 0 =
      lcp (suffix s (is.getD j 0)) (suffix s (is.getD (j + 1) 0)) := by
  induction is generalizing j with
  | nil => simp at h
  | cons i is ih =>
    cases is with
    | nil => simp at h
    | cons t ts => cases j with
      | zero => rfl
      | succ j => exact ih j (by simpa using h)

private abbrev row [LinearOrder α] (s : List α) (j : ℕ) := suffix s ((suffixArray s).getD j 0)

private theorem edge_lookup [LinearOrder α] (s : List α) (j : ℕ) (h : j + 1 < s.length) :
    (lcpArray s).getD j 0 = lcp (row s j) (row s (j + 1)) :=
  adj_lookup s _ _ (by simpa using h)

/-- The maximal runs are exactly the occurrence classes of repeated words: the canonical
suffix-array search for their common `k`-prefix returns precisely the incident rows. Conversely,
any search interval of at least two rows yields both strict run boundaries. -/
theorem maximalRun_iff_search [LinearOrder α] (s : List α) {k a b : ℕ} (hk : 0 < k) :
    MaximalRun (lcpArray s) k a b ↔ a < b ∧
      ∃ p : List α, p.length = k ∧ saSearch s p = (a, b + 1) := by
  constructor
  · rintro ⟨_, hab, hb, hall, hleft, hright⟩
    rw [lcpArray_length] at hb
    have hin : b < s.length := by omega
    let p := (row s a).take k
    have he := hall a le_rfl hab
    rw [edge_lookup s a (by omega)] at he
    have hfit := he.trans (lcp_le_left ..)
    have hp : p.length = k := List.length_take.trans (Nat.min_eq_left hfit)
    have inside (j : ℕ) (hl : a ≤ j) (hu : j ≤ b) : p <+: row s j := by
      induction j, hl using Nat.le_induction with
      | base => exact List.take_prefix ..
      | succ j haj ih =>
        have h := hall j haj (by omega)
        rw [edge_lookup s j (by omega), ← hp] at h
        exact (edge_iff (ih (by omega))).mp h
    have spec (j : ℕ) (hj : j < s.length) := saSearch_spec s p j hj
    have ha' := (spec a (by omega)).mpr (inside a le_rfl (by omega))
    have hb' := (spec b hin).mpr (inside b (by omega) le_rfl)
    obtain ⟨hse, hend⟩ := saSearch_bounds s p
    refine ⟨hab, p, hp, Prod.ext ?_ ?_⟩
    · change (saSearch s p).1 = a
      by_contra hn
      have hm := (spec (a - 1) (by omega)).mp ⟨by omega, by omega⟩
      have hh := (edge_iff hm).mpr (show p <+: row s (a - 1 + 1) by
        rw [show a - 1 + 1 = a by omega]; exact inside a le_rfl (by omega))
      rw [← edge_lookup s (a - 1) (by omega), hp] at hh
      omega
    · change (saSearch s p).2 = b + 1
      by_contra hn
      have hm := (spec (b + 1) (by omega)).mp ⟨by omega, by omega⟩
      have hh := (edge_iff (inside b (by omega) le_rfl)).mpr hm
      rw [← edge_lookup s b (by omega), hp] at hh
      rw [lcpArray_length] at hright
      omega
  · rintro ⟨hab, p, hp, he⟩
    obtain ⟨_, hb⟩ := saSearch_bounds s p
    rw [he] at hb
    change b + 1 ≤ s.length at hb
    have spec (j : ℕ) (hj : j < s.length) : a ≤ j ∧ j ≤ b ↔ p <+: row s j := by
      have h := saSearch_spec s p j hj
      rw [he] at h
      exact (and_congr_right fun _ => Nat.lt_succ_iff.symm).trans h
    refine ⟨hk, hab, by rw [lcpArray_length]; omega, ?_, ?_, ?_⟩
    · intro j hl hu
      rw [edge_lookup s j (by omega), ← hp]
      exact (edge_iff ((spec j (by omega)).mp ⟨hl, by omega⟩)).mpr
        ((spec (j + 1) (by omega)).mp ⟨by omega, by omega⟩)
    · by_cases hz : a = 0
      · exact Or.inl hz
      · right
        rw [edge_lookup s (a - 1) (by omega), show a - 1 + 1 = a by omega, lcp_comm, ← hp]
        apply lt_of_not_ge
        intro h
        have hm := (edge_iff ((spec a (by omega)).mp ⟨le_rfl, by omega⟩)).mp h
        have := (spec (a - 1) (by omega)).mpr hm
        omega
    · by_cases hz : b = (lcpArray s).length
      · exact Or.inl hz
      · rw [lcpArray_length] at hz
        right
        rw [edge_lookup s b (by omega), ← hp]
        apply lt_of_not_ge
        intro h
        have hm := (edge_iff ((spec b (by omega)).mp ⟨by omega, le_rfl⟩)).mp h
        have := (spec (b + 1) (by omega)).mpr hm
        omega

/-- The size of the suffix-array search interval for a nonempty pattern is its actual number
of occurrences in the text. In particular a maximal run `[a, b)` has multiplicity `b + 1 - a`. -/
theorem occurrenceCount_eq_interval [LinearOrder α] (s p : List α) (hp : p ≠ []) :
    occurrenceCount s p = (saSearch s p).2 - (saSearch s p).1 := by
  let sa := suffixArray s
  have enum : (List.range s.length).map (fun j => sa.getD j 0) = sa := by
    apply List.ext_getElem (by simp [sa])
    intro j _ _
    rw [List.getElem_map, List.getElem_range, List.getElem_eq_getD 0]
  rw [← freq_sa s p hp]
  change sa.countP _ = _
  rw [← enum, List.countP_map, List.countP_eq_length_filter]
  let hits := (List.range s.length).filter fun j => p.isPrefixOf (row s j)
  change hits.length = _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hinter : hits.toFinset = Finset.Ico (saSearch s p).1 (saSearch s p).2 := by
    ext j
    simp only [hits, List.mem_toFinset, List.mem_filter, List.mem_range,
      List.isPrefixOf_iff_prefix, Finset.mem_Ico]
    constructor
    · rintro ⟨hj, h⟩
      exact (saSearch_spec s p j hj).mpr h
    · intro h
      have hb := (saSearch_bounds s p).2
      exact ⟨by omega, (saSearch_spec s p j (by omega)).mp h⟩
  rw [hinter, Nat.card_Ico]

/-- Compute distinct nonempty substrings from the supplied edge list in one `List.foldl`.
The second accumulator is incremented only by a visit to an actual edge. -/
def substringScan (n : ℕ) (edges : List ℕ) : ℕ × ℕ :=
  let t := edges.foldl (fun (acc : ℕ × ℕ) d => (acc.1 + d, acc.2 + 1)) (0, 0)
  (n * (n + 1) / 2 - t.1, t.2)

/-- Correct count and exact number of visited edges for the total-substring scan.
Neither the cost of sorting suffixes nor the cost of constructing LCPs is included. -/
theorem substringScan_spec [LinearOrder α] (s : List α) :
    substringScan s.length (lcpArray s) = ((substrings s 0 s.length).card, s.length - 1) := by
  have fold (ds : List ℕ) (a b : ℕ) :
      ds.foldl (fun (acc : ℕ × ℕ) d => (acc.1 + d, acc.2 + 1)) (a, b) =
        (a + ds.sum, b + ds.length) := by
    induction ds generalizing a b with
    | nil => simp
    | cons d ds ih => simp [ih, Nat.add_assoc, Nat.add_comm 1]
  simp [substringScan, fold, distinct_substrings_eq]

/-- Distinctness over all nonempty substrings, undefined for the empty input. -/
def distinctRate [DecidableEq α] (s : List α) : Option ℚ :=
  if s.length = 0 then none else some ((substrings s 0 s.length).card /
    ((s.length * (s.length + 1) / 2 : ℕ) : ℚ))

/-- Fraction of the `n-k + 1` valid starts represented by distinct word values. -/
def kmerRate [DecidableEq α] (s : List α) (k : ℕ) : Option ℚ :=
  if 0 < k ∧ k ≤ s.length then
    some ((substrings s (k - 1) k).card / ((s.length - k + 1 : ℕ) : ℚ)) else none

/-- Fraction of valid starts at which a repeated `k`-mer occurs, including its first occurrence. -/
def repeatRate [DecidableEq α] (s : List α) (k : ℕ) : Option ℚ :=
  if 0 < k ∧ k ≤ s.length then
    some (repeatedPositions s k / ((s.length - k + 1 : ℕ) : ℚ)) else none

/-- The normalized form of Lemma 1. -/
theorem distinctRate_eq [LinearOrder α] (s : List α) (hn : s.length ≠ 0) :
    distinctRate s = some (((s.length * (s.length + 1) / 2 - (lcpArray s).sum : ℕ) : ℚ) /
      ((s.length * (s.length + 1) / 2 : ℕ) : ℚ)) := by
  simp [distinctRate, hn, distinct_substrings_eq]

/-- The normalized form of Lemma 2, for lengths with at least one valid start. -/
theorem kmerRate_eq [LinearOrder α] (s : List α) (k : ℕ) (hk : 0 < k ∧ k ≤ s.length) :
    kmerRate s k = some ((distinctScan s.length k (suffixArray s) (0 :: lcpArray s)).1 /
      ((s.length - k + 1 : ℕ) : ℚ)) := by
  simp [kmerRate, hk, distinct_kmers_eq]

/-- The normalized form of Lemma 3. The sum of `r + 1` over edge runs is the numerator, not
itself a rate: the denominator is the number of possible length-`k` starts. -/
theorem repeatRate_eq [LinearOrder α] (s : List α) (k : ℕ) (hk : 0 < k ∧ k ≤ s.length) :
    repeatRate s k = some (((((runLengths k 0 (lcpArray s)).map (· + 1)).sum : ℕ) : ℚ) /
      ((s.length - k + 1 : ℕ) : ℚ)) := by
  simp [repeatRate, hk, repeatedPositions_eq_scan, repeatScan_eq_sum_runs]

/-- The number of distinct length-`k` words occurring exactly `r` times (positive support). -/
def spectrum [DecidableEq α] (s : List α) (k r : ℕ) : ℕ :=
  ((substrings s (k - 1) k).filter (fun p => occurrenceCount s p = r)).card

/-- Grouping the repeat numerator by multiplicity gives the weighted frequency spectrum.
`C(k,r)` counts values; the factor `r` turns them into positions. -/
theorem repeatedPositions_eq_spectrum [DecidableEq α] (s : List α) (k : ℕ) :
    repeatedPositions s k = ∑ r ∈ Finset.Ioc 1 s.length, r * spectrum s k r := by
  let words := (substrings s (k - 1) k).filter fun p => 1 < occurrenceCount s p
  have maps (p : List α) (hp : p ∈ words) : occurrenceCount s p ∈ Finset.Ioc 1 s.length := by
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hp
    have hlen := (mem_substrings s p _ _).mp hm
    have hne : p ≠ [] := by intro he; simp [he] at hlen
    have bound : occurrenceCount s p ≤ s.length := by
      unfold occurrenceCount
      rw [List.range_succ, List.filter_append]
      simpa [List.drop_length, hne] using
        (List.length_filter_le (fun i => p.isPrefixOf (s.drop i)) (List.range s.length))
    exact Finset.mem_Ioc.mpr ⟨hr, bound⟩
  unfold repeatedPositions
  rw [← Finset.sum_filter]
  change (∑ p ∈ words, id (occurrenceCount s p)) = _
  rw [← Finset.sum_fiberwise_of_maps_to' maps id]
  apply Finset.sum_congr rfl
  intro r hr
  have eqs : words.filter (fun p => occurrenceCount s p = r) =
      (substrings s (k - 1) k).filter (fun p => occurrenceCount s p = r) := by
    ext p
    have h := (Finset.mem_Ioc.mp hr).1
    simp only [words, Finset.mem_filter]
    grind
  simp [eqs, spectrum, Nat.mul_comm]

/-- The frequency-spectrum formula for the rate includes the divisor `n - k + 1`.
Without that divisor the weighted spectrum computes the repeat *count*. -/
theorem repeatRate_eq_spectrum [DecidableEq α] (s : List α) (k : ℕ) (hk : 0 < k ∧ k ≤ s.length) :
    repeatRate s k = some (((∑ r ∈ Finset.Ioc 1 s.length, r * spectrum s k r : ℕ) : ℚ) /
      ((s.length - k + 1 : ℕ) : ℚ)) := by
  simp [repeatRate, hk, repeatedPositions_eq_spectrum]

end Cslib.Bioinformatics.Indexing.LCPComplexity
