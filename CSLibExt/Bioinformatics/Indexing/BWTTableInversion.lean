/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.BWT
import Std.Data.TreeMap.Lemmas

/-!
# Table-driven Burrows–Wheeler inversion with a sentinel

A forward pass over the last column records the number of previous occurrences at each row
and the total frequency of each symbol. A pass over the frequency buckets in symbol order
computes their starting rows. Adding the start of a symbol's bucket to its occurrence rank
produces the LF table. Inversion uses indexed lookups in that table and in the last column.

This is the table construction and backward walk of Burrows and Wheeler, *A block-sorting
lossless data compression algorithm*, SRC Research Report 124 (1994), §2, Algorithm D2–D3
(pp. 3–4; see also §4.2 for the counting passes). The report uses the last column and the row
index of the original word. Here the unique minimum sentinel fixes the starting row to `0`
(the row starting with the sentinel), and the walk reads `|L| - 1` letters, omitting the sentinel.
-/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BWT

private abbrev Buckets (α : Type*) [LinearOrder α] := Std.TreeMap (WithBot α) ℕ compare

-- Record each count before updating it, so ranks are zero-based within a bucket.
private def scanRanks {α : Type*} [LinearOrder α] (counts : Buckets α) (ranks : Array ℕ) :
    List (WithBot α) → Buckets α × Array ℕ
  | [] => (counts, ranks)
  | c :: cs =>
      let n := counts.getD c 0
      scanRanks (counts.insert c (n + 1)) (ranks.push n) cs

/-- The zero-based occurrence rank of `L[r]` in the prefix strictly before row `r`. -/
def lastColumnRanks {α : Type*} [LinearOrder α] (L : List (WithBot α)) : Array ℕ :=
  (scanRanks ∅ #[] L).2

private theorem getD_increment {α : Type*} [LinearOrder α] (counts : Buckets α)
    (c d : WithBot α) :
    (counts.insert c (counts.getD c 0 + 1)).getD d 0 =
      counts.getD d 0 + if c = d then 1 else 0 := by
  by_cases h : c = d <;> simp [Std.TreeMap.getD_insert, h]

private theorem scanRanks_counts {α : Type*} [LinearOrder α] (L : List (WithBot α))
    (counts : Buckets α) (ranks : Array ℕ) (d : WithBot α) :
    (scanRanks counts ranks L).1.getD d 0 = counts.getD d 0 + L.count d := by
  induction L generalizing counts ranks with
  | nil => simp [scanRanks]
  | cons c cs ih =>
      simp only [scanRanks, ih, getD_increment, List.count_cons, beq_iff_eq]
      omega

private theorem scanRanks_before {α : Type*} [LinearOrder α] (L : List (WithBot α))
    (counts : Buckets α) (ranks : Array ℕ) (r : ℕ) (hr : r < ranks.size) :
    (scanRanks counts ranks L).2[r]? = ranks[r]? := by
  induction L generalizing counts ranks with
  | nil => rfl
  | cons c cs ih =>
      rw [scanRanks, ih _ _ (by simpa using Nat.lt_succ_of_lt hr), Array.getElem?_push_lt hr,
        getElem?_pos ranks r hr]

private theorem scanRanks_rank {α : Type*} [LinearOrder α] (L : List (WithBot α))
    (counts : Buckets α) (ranks : Array ℕ) (r : ℕ) (hr : r < L.length) :
    (scanRanks counts ranks L).2[ranks.size + r]? =
      some (counts.getD L[r] 0 + rank L L[r] r) := by
  induction L generalizing counts ranks r with
  | nil => simp at hr
  | cons c cs ih =>
      cases r with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, rank, List.take_zero, List.count_nil]
          rw [scanRanks, scanRanks_before cs _ _ _ (by simp), Array.getElem?_push_size]
      | succ r =>
          have hr' : r < cs.length := by simpa using hr
          simp only [scanRanks, List.getElem_cons_succ]
          rw [show ranks.size + (r + 1) = (ranks.push (counts.getD c 0)).size + r by
            simp; omega, ih _ _ _ hr', getD_increment]
          simp only [rank, List.take_succ_cons, List.count_cons, beq_iff_eq]
          ac_rfl

/-- At every valid row the precomputed entry counts the previous occurrences of its letter. -/
theorem lastColumnRanks_getElem? {α : Type*} [LinearOrder α] (L : List (WithBot α))
    (r : ℕ) (hr : r < L.length) : (lastColumnRanks L)[r]? = some (rank L L[r] r) := by
  simpa [lastColumnRanks] using scanRanks_rank L ∅ #[] r hr

-- Traverse the occupied buckets in increasing key order, replacing sizes by starting rows.
private def bucketStarts {α : Type*} [LinearOrder α] (offset : ℕ) (starts : Buckets α) :
    List (WithBot α × ℕ) → Buckets α
  | [] => starts
  | (c, n) :: cs => bucketStarts (offset + n) (starts.insert c offset) cs

-- For the correctness proof only, expand bucket counts back to a list of letters.
private def expandBuckets {α : Type*} (xs : List (WithBot α × ℕ)) : List (WithBot α) :=
  xs.flatMap fun (c, n) => List.replicate n c

private theorem key_of_mem_expandBuckets {α : Type*} {xs : List (WithBot α × ℕ)}
    {c : WithBot α} (h : c ∈ expandBuckets xs) : c ∈ xs.map Prod.fst := by
  obtain ⟨⟨d, n⟩, hdn, hc⟩ := List.mem_flatMap.mp h
  have he := (List.mem_replicate.mp hc).2
  exact List.mem_map.mpr ⟨(d, n), hdn, he.symm⟩

private theorem count_expandBuckets_of_mem {α : Type*} [LinearOrder α]
    (xs : List (WithBot α × ℕ)) (hs : xs.Pairwise (fun a b => a.1 < b.1))
    (c : WithBot α) (n : ℕ) (hc : (c, n) ∈ xs) : (expandBuckets xs).count c = n := by
  induction xs with
  | nil => simp at hc
  | cons p xs ih =>
      obtain ⟨d, m⟩ := p
      obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
      rw [show expandBuckets ((d, m) :: xs) = List.replicate m d ++ expandBuckets xs by
        rfl, List.count_append, List.count_replicate]
      rcases List.mem_cons.mp hc with he | hc
      · cases he
        have hn : c ∉ expandBuckets xs := by
          intro h
          obtain ⟨q, hq, he⟩ := List.mem_map.mp (key_of_mem_expandBuckets h)
          exact (lt_irrefl c) (he ▸ hlt q hq)
        simp [List.count_eq_zero_of_not_mem hn]
      · have hne : d ≠ c := ne_of_lt (hlt _ hc)
        simp [hne, ih hs hc]

private theorem expandBuckets_perm {α : Type*} [LinearOrder α] (L : List (WithBot α)) :
    (expandBuckets ((scanRanks ∅ #[] L).1.toList)).Perm L := by
  let m := (scanRanks ∅ #[] L).1
  apply List.perm_iff_count.mpr
  intro c
  have hcount : m.getD c 0 = L.count c := by simpa [m] using scanRanks_counts L ∅ #[] c
  have hs : m.toList.Pairwise (fun a b => a.1 < b.1) :=
    m.ordered_keys_toList.imp fun h => compare_lt_iff_lt.mp h
  cases h : m[c]? with
  | none =>
      have hn : c ∉ expandBuckets m.toList := by
        intro hc
        obtain ⟨⟨d, n⟩, hp, hd⟩ := List.mem_map.mp (key_of_mem_expandBuckets hc)
        change d = c at hd
        subst d
        have hp' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
        rw [h] at hp'
        contradiction
      exact (List.count_eq_zero_of_not_mem hn).trans (by
        simpa only [Std.TreeMap.getD_eq_getD_getElem?, h, Option.getD_none] using hcount)
  | some n =>
      have hmem : (c, n) ∈ m.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
      have hval : m.getD c 0 = n := by rw [Std.TreeMap.getD_eq_getD_getElem?, h]; rfl
      exact (count_expandBuckets_of_mem _ hs c n hmem).trans (hval.symm.trans hcount)

private theorem countLess_expandBuckets_cons {α : Type*} [LinearOrder α]
    (xs : List (WithBot α × ℕ)) (c d : WithBot α) (n : ℕ) :
    countLess (expandBuckets ((d, n) :: xs)) c =
      (if d < c then n else 0) + countLess (expandBuckets xs) c := by
  simp [countLess, expandBuckets, List.countP_append, List.countP_replicate]

private theorem bucketStarts_getD {α : Type*} [LinearOrder α] (xs : List (WithBot α × ℕ))
    (hs : xs.Pairwise (fun a b => a.1 < b.1)) (offset : ℕ) (starts : Buckets α) (c : WithBot α) :
    (bucketStarts offset starts xs).getD c 0 =
      if c ∈ xs.map Prod.fst then offset + countLess (expandBuckets xs) c else starts.getD c 0 := by
  induction xs generalizing offset starts with
  | nil => simp [bucketStarts]
  | cons p xs ih =>
      obtain ⟨d, n⟩ := p
      obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
      rw [bucketStarts, ih hs]
      by_cases he : d = c
      · subst d
        have hnot : c ∉ xs.map Prod.fst := by
          intro h
          obtain ⟨q, hq, he⟩ := List.mem_map.mp h
          exact (lt_irrefl c) (he ▸ hlt q hq)
        have hzero : countLess (expandBuckets xs) c = 0 := by
          apply List.countP_eq_zero.mpr
          intro d hd
          obtain ⟨q, hq, he⟩ := List.mem_map.mp (key_of_mem_expandBuckets hd)
          exact fun hc => (not_lt_of_gt (he ▸ hlt q hq)) (of_decide_eq_true hc)
        simp [hnot, hzero, countLess_expandBuckets_cons]
      · by_cases hc : c ∈ xs.map Prod.fst
        · obtain ⟨q, hq, hq'⟩ := List.mem_map.mp hc
          have hdc : d < c := hq' ▸ hlt q hq
          simp [hc, hdc, countLess_expandBuckets_cons, Nat.add_assoc]
        · simp [hc, Ne.symm he, he, Std.TreeMap.getD_insert]

/-- The LF table of a last column: at each row, add its stored occurrence rank to the
start of its symbol's bucket. -/
def lfTable {α : Type*} [LinearOrder α] (L : List (WithBot α)) : Array ℕ :=
  let (counts, ranks) := scanRanks ∅ #[] L
  let starts := bucketStarts 0 ∅ counts.toList
  L.toArray.mapIdx fun r c => starts.getD c 0 + ranks[r]?.getD 0

/-- At every valid row the LF table stores the canonical LF destination. -/
theorem lfTable_getElem? {α : Type*} [LinearOrder α] (L : List (WithBot α))
    (r : ℕ) (hr : r < L.length) : (lfTable L)[r]? = some (lf L r) := by
  let m := (scanRanks ∅ #[] L).1
  have hp : (expandBuckets m.toList).Perm L := expandBuckets_perm L
  have hkey : L[r] ∈ m.toList.map Prod.fst :=
    key_of_mem_expandBuckets (hp.mem_iff.mpr (List.getElem_mem hr))
  have hs : m.toList.Pairwise (fun a b => a.1 < b.1) :=
    m.ordered_keys_toList.imp fun h => compare_lt_iff_lt.mp h
  have hstart : (bucketStarts 0 ∅ m.toList).getD L[r] 0 = countLess L L[r] := by
    rw [bucketStarts_getD _ hs, ite_eq_left hkey, Nat.zero_add]
    exact hp.countP_eq _
  change (L.toArray.mapIdx fun i c => (bucketStarts 0 ∅ m.toList).getD c 0 +
    (lastColumnRanks L)[i]?.getD 0)[r]? = some (lf L r)
  simp only [Array.getElem?_mapIdx, List.getElem?_toArray, List.getElem?_eq_getElem hr,
    Option.map_some, lastColumnRanks_getElem? _ _ hr, Option.getD_some, hstart,
    lf, List.getD_eq_getElem?_getD]

private def invertTableAux {α : Type*} (column : Array (WithBot α)) (next : Array ℕ) :
    ℕ → ℕ → List (WithBot α) → List (WithBot α)
  | 0, _, acc => acc
  | k + 1, r, acc =>
      let predecessor := next[r]?.getD 0
      let letter := column[r]?.getD ⊥
      invertTableAux column next k predecessor (letter :: acc)

/-- Starting at row `0`, follow the LF table for `|L| - 1` steps, prepending each letter read.
The column and the LF table are both indexed arrays. -/
def invertTable {α : Type*} [LinearOrder α] (L : List (WithBot α)) : List (WithBot α) :=
  let column := L.toArray
  invertTableAux column (lfTable L) (column.size - 1) 0 []

private theorem invertTableAux_bwt {α : Type*} [LinearOrder α] (t : List α)
    (k r : ℕ) (hr : r < (bwt t).length) (acc : List (WithBot α)) :
    invertTableAux (bwt t).toArray (lfTable (bwt t)) k r acc =
      (invertAux (bwt t) k r).reverse ++ acc := by
  induction k generalizing r acc with
  | zero => simp [invertTableAux, invertAux]
  | succ k ih =>
      have hn : lf (bwt t) r < (bwt t).length := by
        simpa only [length_bwt] using (sortedRotations_getD_lf t r (length_bwt t ▸ hr)).1
      simp only [invertTableAux, lfTable_getElem? _ _ hr, Option.getD_some, List.getElem?_toArray,
        ← List.getD_eq_getElem?_getD, ih _ hn, invertAux, List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- On the BWT of a text with its minimum sentinel, the table-driven walk gives the same
inversion as the canonical LF walk. -/
theorem invertTable_bwt_eq_invert {α : Type*} [LinearOrder α] (t : List α) :
    invertTable (bwt t) = invert (bwt t) := by
  simp [invertTable, invert, invertTableAux_bwt t _ 0 (by simp [length_bwt])]

/-- Table-driven inversion recovers the original text, lifted to `WithBot` without its sentinel. -/
theorem invertTable_bwt {α : Type*} [LinearOrder α] (t : List α) :
    invertTable (bwt t) = t.map (↑) :=
  (invertTable_bwt_eq_invert t).trans (invert_bwt t)

end Cslib.Bioinformatics.Indexing.BWT
