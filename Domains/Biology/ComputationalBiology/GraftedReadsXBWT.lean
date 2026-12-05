/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import CSLibExt.Bioinformatics.Indexing.BWT
public import MathlibExt.Combinatorics.Tree.XBWT
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# XBWT runs of reads grafted onto an assembled genome

Gagie, Gourdel and Manzini index a readset aligned to an assembled genome `G` by grafting the
reads onto `G` and taking the eXtended Burrows–Wheeler transform (XBWT) of the resulting
edge-labelled tree. Here a read aligned to `G` (`AlignedRead`) is a word `word` with an alignment
start `start ∈ {0, …, |G|}`, and `graftedTree G reads` is the tree whose trunk is the path
spelling `G` from the root, with each read grafted as a path that leaves the trunk vertex reached
after the first `start` letters of `G` and spells `word`.

Runs are counted by `MathlibExt.Combinatorics.Tree.XBWT.runCount`, an XBWT is
`MathlibExt.Combinatorics.Tree.XBWT.LabelledForest.IsXBWT` (vertices sorted by their upward
labels, ties in any order, outgoing labels in any order within a vertex), and `bwt` is the
Burrows–Wheeler transform of `CSLibExt.Bioinformatics.Indexing.BWT`, with end-of-string symbol
`⊥` smaller than every letter.

## Main results

* `runCount_eq_of_isXBWT`: if every read is a prefix of `G.drop start`, that is, equals the
  substring of `G` at its aligned position, then every XBWT `L` of `graftedTree G reads`
  satisfies `runCount L = runCount ((bwt G.reverse).filter (· ≠ ⊥))`: it has exactly as many runs
  as the Burrows–Wheeler transform of the reverse of `G` with the end-of-string symbol deleted.
* `runCount_le_of_isXBWT`: for arbitrary reads aligned to `G`, every XBWT `L` of
  `graftedTree G reads` satisfies
  `runCount L ≤ runCount ((bwt G.reverse).filter (· ≠ ⊥)) + 2 * ∑ errorTail G r`, the sum over
  the reads, where `errorTail G r` is the number of letters of the read from its first
  difference with `G` at the aligned position to its end.
* `runCount_sub_div_le_two_mul_meanErrorTail`: for a nonempty list of reads, the number of
  additional runs per read is at most `2 * meanErrorTail G reads`, twice the average error tail.
* `errorTail_eq_zero_iff` and `errorTail_le_of_take_eq`: the error tail vanishes exactly for a
  read that is a prefix of `G.drop start`, and is at most `|word| - q` when the first `q`
  letters of the read agree with `G` at the aligned position.

## References

* T. Gagie, G. Gourdel and G. Manzini, *Compressing and Indexing Aligned Readsets*,
  arXiv:1809.07320v5 (2021), Section 3, Theorems 1 and 2; WABI 2021, LIPIcs 201, Paper 13.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.GraftedReadsXBWT

open scoped List
open MathlibExt.Combinatorics.Tree.XBWT Cslib.Bioinformatics.Indexing.BWT
open Cslib.Algorithms.Lean.SuffixArray (lcp)

variable {α : Type*}

/-- **Read aligned to a genome.** For a genome of length `n`, an aligned read is a word `word`
together with its alignment start `start ∈ {0, …, n}`, the number of genome letters before the
position where the read is aligned.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Abstract and Section 3 (reads grafted onto the assembled genome at the
starting positions of their alignments). -/
structure AlignedRead (n : ℕ) (α : Type*) where
  start : Fin (n + 1)
  word : List α

/-- **Vertices of a genome with grafted reads.** The trunk vertices `Sum.inl k` for
`k = 0, …, |G|` and, for each read index `i`, the read vertices `Sum.inr ⟨i, j⟩` for
`j < |reads[i].word|`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 1 (the genome as a trunk with the sampled
substrings grafted onto it). -/
abbrev GraftVertex (G : List α) (reads : List (AlignedRead G.length α)) : Type :=
  Fin (G.length + 1) ⊕ (Σ i : Fin reads.length, Fin reads[i].word.length)

/-- **Genome with grafted reads.** The edge-labelled tree on `GraftVertex G reads` rooted at
`Sum.inl 0`. The trunk is the path `inl 0 → inl 1 → ⋯ → inl |G|`, the edge into `inl (k + 1)`
labelled `G[k]`. Read `i` is the path `inl s → inr ⟨i, 0⟩ → ⋯ → inr ⟨i, |w| - 1⟩`, where
`s = reads[i].start` and `w = reads[i].word`, the edge into `inr ⟨i, j⟩` labelled `w[j]`. The
depth of `inl k` is `k` and the depth of `inr ⟨i, j⟩` is `s + j + 1`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 1 (a labelled tree formed by grafting the sampled
substrings in the positions where they were sampled). -/
def graftedTree (G : List α) (reads : List (AlignedRead G.length α)) :
    LabelledForest (GraftVertex G reads) α where
  parent v := match v with
    | .inl k =>
      if h : k.val = 0 then none
      else some (.inl ⟨k.val - 1, by have := k.isLt; omega⟩,
        G[k.val - 1]'(by have := k.isLt; omega))
    | .inr ⟨i, j⟩ =>
      some ((if h : j.val = 0 then .inl reads[i].start
        else .inr ⟨i, ⟨j.val - 1, by have := j.isLt; omega⟩⟩), reads[i].word[j])
  depth v := match v with
    | .inl k => k.val
    | .inr ⟨i, j⟩ => reads[i].start.val + j.val + 1
  depth_parent v u a h := by
    rcases v with k | ⟨i, j⟩
    · simp only at h
      split_ifs at h with hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only
      omega
    · simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      split_ifs with hj
      · simp only
        omega
      · simp only
        omega

section Errors

variable [DecidableEq α]

/-- **Matched prefix length of a read.** `matchLength G r = lcp r.word (G.drop r.start)`: the
length of the longest common prefix of the read and the suffix of `G` after its first `r.start`
letters.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (the symbols of a read before its first
difference). -/
def matchLength (G : List α) (r : AlignedRead G.length α) : ℕ :=
  lcp r.word (G.drop r.start)

/-- **Error tail of a read.** `errorTail G r = r.word.length - matchLength G r`: the number of
letters of the read from its first difference with `G` at the aligned position to its end.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (the distance from the first difference to the
end of the substring). -/
def errorTail (G : List α) (r : AlignedRead G.length α) : ℕ :=
  r.word.length - matchLength G r

/-- **Average error tail of a readset.** `meanErrorTail G reads` is the rational number
`(∑ errorTail G r) / |reads|`, the sum over the reads, which is `0` when `reads = []`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (the average distance `δ` from the first
difference to the end of the substring). -/
def meanErrorTail (G : List α) (reads : List (AlignedRead G.length α)) : ℚ :=
  ((reads.map (errorTail G)).sum : ℚ) / reads.length

/-- **Error tail of an exactly matching read.** `errorTail G r = 0` exactly when the read is a
prefix of `G.drop r.start`, that is, when it equals the substring of `G` at its aligned
position.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (`d = 0` for a substring without
differences). -/
theorem errorTail_eq_zero_iff (G : List α) (r : AlignedRead G.length α) :
    errorTail G r = 0 ↔ r.word <+: G.drop r.start := by
  have hle : lcp r.word (G.drop r.start) ≤ r.word.length :=
    Cslib.Algorithms.Lean.SuffixArray.lcp_le_left _ _
  unfold errorTail matchLength
  constructor
  · intro h
    have heq : r.word.length ≤ lcp r.word (G.drop r.start) := by omega
    obtain ⟨hmin, htake⟩ := Cslib.Algorithms.Lean.SuffixArray.le_lcp_iff.mp heq
    rw [List.prefix_iff_eq_take, ← htake, List.take_length]
  · intro h
    have hl : r.word.length ≤ lcp r.word (G.drop r.start) := by
      refine Cslib.Algorithms.Lean.SuffixArray.le_lcp_iff.mpr ⟨le_min le_rfl h.length_le, ?_⟩
      rw [List.take_length]
      exact List.prefix_iff_eq_take.mp h
    omega

/-- **Error tail of a read whose first `q` letters match.** If `q ≤ |r.word|` and the first `q`
letters of the read agree with `G` at the aligned position,
`r.word.take q = (G.drop r.start).take q`, then `errorTail G r ≤ r.word.length - q`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (a first insertion, deletion or substitution
after the first `q` letters). -/
theorem errorTail_le_of_take_eq (G : List α) (r : AlignedRead G.length α) {q : ℕ}
    (hq : q ≤ r.word.length) (h : r.word.take q = (G.drop r.start).take q) :
    errorTail G r ≤ r.word.length - q := by
  have hlen := congrArg List.length h
  rw [List.length_take, List.length_take, min_eq_left hq] at hlen
  have hq' : q ≤ lcp r.word (G.drop r.start) :=
    Cslib.Algorithms.Lean.SuffixArray.le_lcp_iff.mpr
      ⟨le_min hq (by have := min_le_right q (G.drop r.start).length; omega), h⟩
  unfold errorTail matchLength
  omega

/-- Whether a vertex lies on the trunk or on the matched prefix of its read. -/
private def kept (G : List α) (reads : List (AlignedRead G.length α)) :
    GraftVertex G reads → Bool
  | .inl _ => true
  | .inr ⟨i, j⟩ => decide (j.val < matchLength G reads[i])

end Errors

section Proofs

variable (G : List α) (reads : List (AlignedRead G.length α))

private theorem parent_inl_succ (k : ℕ) (hk : k + 1 < G.length + 1) :
    (graftedTree G reads).parent (.inl ⟨k + 1, hk⟩) =
      some (.inl ⟨k, by omega⟩, G[k]'(by omega)) := by
  simp [graftedTree]

private theorem parent_inr_zero (i : Fin reads.length) (h : 0 < reads[i].word.length) :
    (graftedTree G reads).parent (.inr ⟨i, ⟨0, h⟩⟩) =
      some (.inl reads[i].start, reads[i].word[0]) := by
  simp [graftedTree]

private theorem parent_inr_succ (i : Fin reads.length) (j : ℕ)
    (h : j + 1 < reads[i].word.length) :
    (graftedTree G reads).parent (.inr ⟨i, ⟨j + 1, h⟩⟩) =
      some (.inr ⟨i, ⟨j, by omega⟩⟩, reads[i].word[j + 1]) := by
  simp [graftedTree]

private theorem depth_inl (k : Fin (G.length + 1)) :
    (graftedTree G reads).depth (.inl k) = k.val := rfl

private theorem depth_inr (i : Fin reads.length) (j : ℕ) (hj : j < reads[i].word.length) :
    (graftedTree G reads).depth (.inr ⟨i, ⟨j, hj⟩⟩) = reads[i].start.val + j + 1 := rfl

private theorem upLabel_inl (k : ℕ) (hk : k < G.length + 1) :
    (graftedTree G reads).upLabel (.inl ⟨k, hk⟩) = (G.take k).reverse := by
  induction k with
  | zero =>
    rw [LabelledForest.upLabel_eq_nil _ (by simp [graftedTree])]
    simp
  | succ k ih =>
    rw [LabelledForest.upLabel_eq_cons _ (parent_inl_succ G reads k hk), ih (by omega),
      List.take_succ_eq_append_getElem (by omega), List.reverse_append]
    simp

private theorem upLabel_inr (i : Fin reads.length) (j : ℕ) (hj : j < reads[i].word.length) :
    (graftedTree G reads).upLabel (.inr ⟨i, ⟨j, hj⟩⟩) =
      (reads[i].word.take (j + 1)).reverse ++ (G.take reads[i].start).reverse := by
  induction j with
  | zero =>
    rw [LabelledForest.upLabel_eq_cons _ (parent_inr_zero G reads i hj), upLabel_inl,
      List.take_succ_eq_append_getElem hj]
    simp
  | succ j ih =>
    rw [LabelledForest.upLabel_eq_cons _ (parent_inr_succ G reads i j hj), ih (by omega),
      List.take_succ_eq_append_getElem hj, List.reverse_append]
    simp

private theorem read_letter_of_lt_matchLength [DecidableEq α] (r : AlignedRead G.length α)
    {j : ℕ} (hj : j < matchLength G r) :
    j < r.word.length ∧ r.start.val + j < G.length ∧ r.word[j]? = G[r.start.val + j]? := by
  unfold matchLength at hj
  have h1 := Cslib.Algorithms.Lean.SuffixArray.lcp_le_left r.word (G.drop r.start)
  have h2 := Cslib.Algorithms.Lean.SuffixArray.lcp_le_right r.word (G.drop r.start)
  have ht := Cslib.Algorithms.Lean.SuffixArray.take_eq_of_le_lcp (x := r.word)
    (y := G.drop r.start) (q := j + 1) (by omega)
  rw [List.length_drop] at h2
  refine ⟨by omega, by omega, ?_⟩
  have hj' := congrArg (fun l => l[j]?) ht
  simp only [List.getElem?_take_of_lt (Nat.lt_succ_self j), List.getElem?_drop] at hj'
  exact hj'

private theorem kept_upLabel [DecidableEq α] {v : GraftVertex G reads}
    (hv : kept G reads v = true) :
    (graftedTree G reads).depth v ≤ G.length ∧
      (graftedTree G reads).upLabel v = (G.take ((graftedTree G reads).depth v)).reverse := by
  rcases v with ⟨k, hk⟩ | ⟨i, ⟨j, hj⟩⟩
  · exact ⟨by rw [depth_inl]; omega, by rw [upLabel_inl, depth_inl]⟩
  · have hm : j < matchLength G reads[i] := by simpa [kept] using hv
    obtain ⟨-, hs, -⟩ := read_letter_of_lt_matchLength G reads[i] hm
    have ht := Cslib.Algorithms.Lean.SuffixArray.take_eq_of_le_lcp (x := reads[i].word)
      (y := G.drop reads[i].start) (q := j + 1) (by unfold matchLength at hm; omega)
    refine ⟨by rw [depth_inr]; omega, ?_⟩
    rw [upLabel_inr, depth_inr, ht, ← List.reverse_append, ← List.take_add, Nat.add_assoc]

private theorem kept_parent [DecidableEq α] {c v : GraftVertex G reads} {a : α}
    (h : (graftedTree G reads).parent c = some (v, a)) (hc : kept G reads c = true) :
    kept G reads v = true ∧ G[(graftedTree G reads).depth v]? = some a := by
  rcases c with ⟨k, hk⟩ | ⟨i, ⟨j, hj⟩⟩
  · rcases k with _ | k
    · simp [graftedTree] at h
    · rw [parent_inl_succ] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, by rw [depth_inl]; exact List.getElem?_eq_getElem _⟩
  · have hm : j < matchLength G reads[i] := by simpa [kept] using hc
    obtain ⟨-, hs, hw⟩ := read_letter_of_lt_matchLength G reads[i] hm
    rcases j with _ | j
    · rw [parent_inr_zero] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨rfl, ?_⟩
      have hw' : reads[i].word[0]? = G[reads[i].start.val]? := by simpa using hw
      rw [depth_inl, ← hw', List.getElem?_eq_getElem hj]
    · rw [parent_inr_succ] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨by simp only [kept, decide_eq_true_eq]; omega, ?_⟩
      rw [depth_inr, Nat.add_assoc, ← hw, List.getElem?_eq_getElem hj]

variable [LinearOrder α]

omit [LinearOrder α] in
private theorem rotate_withSentinel (t : List α) (i : ℕ) (hi : i ≤ t.length) :
    (withSentinel t).rotate i = (t.drop i).map (↑) ++ ⊥ :: (t.take i).map (↑) := by
  rw [List.rotate_eq_drop_append_take (by simp [withSentinel]; omega)]
  unfold withSentinel
  have hm : i ≤ (t.map (WithBot.some)).length := by simpa using hi
  rw [List.drop_append_of_le_length hm, List.take_append_of_le_length hm]
  simp only [← List.map_drop, ← List.map_take, List.append_assoc, List.singleton_append]

omit [LinearOrder α] in
private theorem getLastD_rotate_succ (t : List α) (k : ℕ) (hk : k < t.length) :
    ((withSentinel t).rotate (k + 1)).getLastD ⊥ = ↑t[k] := by
  rw [rotate_withSentinel t (k + 1) (by omega), List.take_succ_eq_append_getElem hk]
  simp only [List.map_append, List.map_singleton]
  rw [← List.cons_append, ← List.append_assoc, List.getLastD_concat]

private theorem map_coe_append_bot_lt_iff {u v : List α} (huv : u ≠ v)
    (X Y : List (WithBot α)) :
    u.map (↑) ++ ⊥ :: X < v.map (↑) ++ ⊥ :: Y ↔ u < v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl huv
    | cons b v =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append]
      exact iff_of_true (List.Lex.rel (WithBot.bot_lt_coe b)) (List.nil_lt_cons b v)
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append]
      exact iff_of_false (not_lt.mpr (le_of_lt (List.Lex.rel (WithBot.bot_lt_coe a))))
        (List.not_lt_nil _)
    | cons b v =>
      simp only [List.map_cons, List.cons_append, List.cons_lt_cons_iff, WithBot.coe_lt_coe,
        WithBot.coe_inj]
      by_cases hab : a = b
      · subst hab
        have huv' : u ≠ v := fun h => huv (h ▸ rfl)
        simp [ih huv']
      · simp [hab]

private theorem drop_lt_drop_of_rotate_le {t : List α} {i j : ℕ} (hi : i ≤ t.length)
    (hj : j ≤ t.length) (hij : i ≠ j)
    (h : (withSentinel t).rotate i ≤ (withSentinel t).rotate j) : t.drop i < t.drop j := by
  have hne : t.drop i ≠ t.drop j := fun e => hij (by
    have := congrArg List.length e
    simp only [List.length_drop] at this
    omega)
  rw [rotate_withSentinel t i hi, rotate_withSentinel t j hj] at h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exact absurd h (not_le.mpr ((map_coe_append_bot_lt_iff hne.symm _ _).mpr hgt))

private theorem mem_sortedRotations_iff (t : List α) {i : ℕ} :
    i ∈ sortedRotations t ↔ i ≤ t.length := by
  unfold sortedRotations
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_range]
  omega

private theorem pairwise_drop_sortedRotations (t : List α) :
    (sortedRotations t).Pairwise fun i j => t.drop i < t.drop j := by
  have hnd : (sortedRotations t).Nodup := by
    unfold sortedRotations
    exact (List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range
  exact ((pairwise_sortedRotations t).and hnd).imp_of_mem fun hi hj h =>
    drop_lt_drop_of_rotate_le ((mem_sortedRotations_iff t).mp hi)
      ((mem_sortedRotations_iff t).mp hj) h.2 h.1

/-- The letter of `G` that follows a prefix whose reverse is `k`, or `⊥` past the end. -/
private def labW (k : List α) : WithBot α := (G[k.length]?).elim ⊥ (↑)

private theorem map_filter_map_eq {β γ : Type*} (l : List β) (f g : β → γ) (p : γ → Bool)
    (q : β → Bool) (hpq : ∀ x ∈ l, p (f x) = q x) (hfg : ∀ x ∈ l, q x = true → f x = g x) :
    (l.map f).filter p = (l.filter q).map g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.filter_cons, List.forall_mem_cons] at hpq hfg ⊢
    rw [hpq.1]
    cases hq : q x
    · simp [ih hpq.2 hfg.2]
    · simp [hfg.1 hq, ih hpq.2 hfg.2]

private theorem bwt_reverse_filter :
    (bwt G.reverse).filter (· ≠ ⊥) =
      (((sortedRotations G.reverse).filter (· ≠ 0)).map (G.reverse.drop ·)).map (labW G) := by
  rw [List.map_map, bwt]
  refine map_filter_map_eq _ _ _ _ _ (fun i hi => ?_) (fun i hi hi0 => ?_)
  · have hi' := (mem_sortedRotations_iff _).mp hi
    rcases i with _ | k
    · simp [withSentinel]
    · rw [getLastD_rotate_succ _ k (by omega)]
      simp
  · have hi' := (mem_sortedRotations_iff _).mp hi
    rcases i with _ | k
    · simp at hi0
    · rw [getLastD_rotate_succ _ k (by omega)]
      simp only [List.length_reverse] at hi'
      have hk : G.length - (k + 1) < G.length := by omega
      simp only [Function.comp_apply, labW, List.length_drop, List.length_reverse,
        List.getElem?_eq_getElem hk, Option.elim_some, List.getElem_reverse]
      congr 2
      omega

private theorem flatten_map_sublist {β γ : Type*} {f g : β → List γ} (h : ∀ x, f x <+ g x) :
    ∀ l : List β, (l.map f).flatten <+ (l.map g).flatten
  | [] => List.Sublist.slnil
  | x :: l => by simpa using (h x).append (flatten_map_sublist h l)

/-- The outgoing labels of `v` along edges into the trunk or into matched read letters. -/
private def keptOut (out : GraftVertex G reads → List α) (v : GraftVertex G reads) : List α :=
  (out v).filter fun a => kept G reads v && decide (G[(graftedTree G reads).depth v]? = some a)

private theorem runCount_keptOut {ord : List (GraftVertex G reads)}
    {out : GraftVertex G reads → List α} (hall : ∀ v, v ∈ ord)
    (hsort : ord.Pairwise fun u v =>
      (graftedTree G reads).upLabel u ≤ (graftedTree G reads).upLabel v)
    (hout : ∀ v, (out v : Multiset α) = (graftedTree G reads).outLabels v) :
    runCount (ord.map (keptOut G reads out)).flatten =
      runCount ((bwt G.reverse).filter (· ≠ ⊥)) := by
  have hblock : ∀ v, (keptOut G reads out v).map (↑) =
      List.replicate (keptOut G reads out v).length
        (labW G ((graftedTree G reads).upLabel v)) := by
    intro v
    refine List.eq_replicate_iff.mpr ⟨List.length_map _, fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hp := (List.mem_filter.mp ha).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hd, hup⟩ := kept_upLabel G reads hp.1
    rw [hup]
    simp only [labW, List.length_reverse, List.length_take, min_eq_left hd, hp.2, Option.elim_some]
  have hK : ((ord.filter fun v => (keptOut G reads out v).length ≠ 0).map
      fun v => labW G ((graftedTree G reads).upLabel v)) =
      ((ord.filter fun v => (keptOut G reads out v).length ≠ 0).map
        (graftedTree G reads).upLabel).map (labW G) := by
    rw [List.map_map]
    rfl
  have hfl : ord.map (List.map WithBot.some ∘ keptOut G reads out) = ord.map fun v =>
      List.replicate (keptOut G reads out v).length (labW G ((graftedTree G reads).upLabel v)) :=
    List.map_congr_left fun v _ => hblock v
  rw [← runCount_map_of_injective (WithBot.coe_injective (α := α)), List.map_flatten,
    List.map_map, hfl, ← List.flatMap_def,
    runCount_flatMap_replicate, hK, bwt_reverse_filter]
  refine runCount_map_eq_of_pairwise ?_ ?_ ?_ _
  · exact List.pairwise_map.mpr (hsort.filter _)
  · exact List.pairwise_map.mpr ((pairwise_drop_sortedRotations _).filter _)
  · intro x
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨v, ⟨-, hv⟩, rfl⟩
      obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hv)
      have hp := (List.mem_filter.mp ha).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hd, hup⟩ := kept_upLabel G reads hp.1
      have hlt := (List.getElem?_eq_some_iff.mp hp.2).1
      refine ⟨G.length - (graftedTree G reads).depth v,
        ⟨(mem_sortedRotations_iff _).mpr (by simp only [List.length_reverse]; omega),
          by omega⟩, ?_⟩
      rw [hup, List.reverse_take]
    · rintro ⟨i, ⟨hi, hi0⟩, rfl⟩
      have hi' := (mem_sortedRotations_iff _).mp hi
      simp only [List.length_reverse] at hi'
      have hd : G.length - i < G.length := by omega
      refine ⟨.inl ⟨G.length - i, by omega⟩, ⟨hall _, ?_⟩, ?_⟩
      · have hmem : G[G.length - i] ∈ out (.inl ⟨G.length - i, by omega⟩) := by
          rw [← Multiset.mem_coe, hout, LabelledForest.mem_outLabels]
          exact ⟨.inl ⟨G.length - i + 1, by omega⟩, parent_inl_succ G reads _ _⟩
        have hpos : 0 < (keptOut G reads out (.inl ⟨G.length - i, by omega⟩)).length := by
          unfold keptOut
          exact List.length_filter_pos_iff.mpr ⟨_, hmem, by
            simp [kept, depth_inl, List.getElem?_eq_getElem hd]⟩
        omega
      · rw [upLabel_inl, List.reverse_take]
        congr 1
        omega

private theorem ite_eq_ite_add_ite (P : Prop) [Decidable P] (k : Bool) :
    (if P then 1 else 0 : ℕ) =
      (if P ∧ k = true then 1 else 0) + (if P ∧ k = false then 1 else 0) := by
  cases k <;> by_cases hP : P <;> simp [hP]

omit [LinearOrder α] in
private theorem sum_ite_parent_le (o : Option (GraftVertex G reads)) (k : Bool) :
    ∑ v : GraftVertex G reads, (if o = some v ∧ k = false then 1 else 0) ≤
      (if k = false then 1 else 0) := by
  rcases o with _ | u
  · simp
  · rw [Finset.sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    cases k <;> simp

private theorem sum_range_ite_le (N m : ℕ) :
    ∑ j ∈ Finset.range N, (if m ≤ j then 1 else 0) = N - m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_not_kept :
    ∑ c : GraftVertex G reads, (if kept G reads c = false then 1 else 0) =
      (reads.map (errorTail G)).sum := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← Fin.sum_univ_fun_getElem reads (errorTail G)]
  simp only [kept, Bool.true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add,
    decide_eq_false_iff_not, not_lt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if matchLength G reads[i] ≤ j then 1 else 0),
    sum_range_ite_le]
  rfl

/-- **XBWT run count for exactly matching grafted reads.** Let `G` be a word over a linearly
ordered alphabet and `reads` a list of reads aligned to `G` such that every read is a prefix of
`G.drop r.start`, that is, equals the substring of `G` at its aligned position. Then every XBWT
`L` of `graftedTree G reads` has exactly as many runs as the Burrows–Wheeler transform of
`G.reverse` with its end-of-string symbol `⊥` deleted:
`runCount L = runCount ((bwt G.reverse).filter (· ≠ ⊥))`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 1 and its proof. -/
theorem runCount_eq_of_isXBWT (hexact : ∀ r ∈ reads, r.word <+: G.drop r.start) {L : List α}
    (hL : (graftedTree G reads).IsXBWT L) :
    runCount L = runCount ((bwt G.reverse).filter (· ≠ ⊥)) := by
  obtain ⟨ord, out, -, hall, hsort, hout, rfl⟩ := hL
  have hk : ∀ v, kept G reads v = true := by
    rintro (k | ⟨i, j⟩)
    · rfl
    · have h0 := (errorTail_eq_zero_iff G reads[i]).mpr (hexact _ (List.getElem_mem i.isLt))
      unfold errorTail at h0
      have := j.isLt
      simp only [kept, decide_eq_true_eq]
      omega
  have heq : ord.map (keptOut G reads out) = ord.map out := by
    refine List.map_congr_left fun v _ => List.filter_eq_self.mpr fun a ha => ?_
    have hm : a ∈ (graftedTree G reads).outLabels v := by
      rw [← hout v]
      exact Multiset.mem_coe.mpr ha
    obtain ⟨c, hc⟩ := (LabelledForest.mem_outLabels _ v a).mp hm
    obtain ⟨hv, hg⟩ := kept_parent G reads hc (hk c)
    simp [hv, hg]
  rw [← heq]
  exact runCount_keptOut G reads hall hsort hout

/-- **XBWT run bound for grafted reads with errors.** Let `G` be a word over a linearly ordered
alphabet and `reads` an arbitrary list of reads aligned to `G`. Then every XBWT `L` of
`graftedTree G reads` satisfies
`runCount L ≤ runCount ((bwt G.reverse).filter (· ≠ ⊥)) + 2 * ∑ errorTail G r`, the sum over
the reads: at most two runs more, for each letter of a read from its first difference with `G`
at the aligned position to its end, than the count of `runCount_eq_of_isXBWT`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 2 and its proof. -/
theorem runCount_le_of_isXBWT {L : List α} (hL : (graftedTree G reads).IsXBWT L) :
    runCount L ≤
      runCount ((bwt G.reverse).filter (· ≠ ⊥)) + 2 * (reads.map (errorTail G)).sum := by
  obtain ⟨ord, out, hnd, hall, hsort, hout, rfl⟩ := hL
  have hR := runCount_keptOut G reads hall hsort hout
  have hsub : (ord.map (keptOut G reads out)).flatten <+ (ord.map out).flatten :=
    flatten_map_sublist (fun v => List.filter_sublist) ord
  have huniv : ord.toFinset = Finset.univ := by
    ext v
    simp [hall v]
  have h2 : ∀ v, (Finset.univ.filter fun c => ((graftedTree G reads).parent c).map Prod.fst =
      some v ∧ kept G reads c = true).card ≤ (keptOut G reads out v).length := by
    intro v
    by_cases hex : kept G reads v = true ∧ ∃ a0, G[(graftedTree G reads).depth v]? = some a0
    · obtain ⟨hkv, a0, ha0⟩ := hex
      have hf : keptOut G reads out v = (out v).filter (· = a0) := by
        unfold keptOut
        refine List.filter_congr fun a _ => ?_
        simp [hkv, ha0, eq_comm]
      rw [hf, List.filter_eq, List.length_replicate, ← Multiset.coe_count, hout,
        LabelledForest.count_outLabels]
      refine Finset.card_le_card fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨hpv, hkc⟩ := hc
      rcases hpc : (graftedTree G reads).parent c with _ | ⟨u, b⟩
      · simp [hpc] at hpv
      · simp only [hpc, Option.map_some, Option.some.injEq] at hpv
        subst hpv
        obtain ⟨-, hb⟩ := kept_parent G reads hpc hkc
        rw [ha0, Option.some.injEq] at hb
        rw [hb]
    · have hempty : (Finset.univ.filter fun c => ((graftedTree G reads).parent c).map Prod.fst =
          some v ∧ kept G reads c = true) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun c _ ⟨hpv, hkc⟩ => hex ?_
        rcases hpc : (graftedTree G reads).parent c with _ | ⟨u, b⟩
        · simp [hpc] at hpv
        · simp only [hpc, Option.map_some, Option.some.injEq] at hpv
          subst hpv
          obtain ⟨hk, hb⟩ := kept_parent G reads hpc hkc
          exact ⟨hk, b, hb⟩
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hlen : ((ord.map out).flatten).length ≤
      ((ord.map (keptOut G reads out)).flatten).length + (reads.map (errorTail G)).sum := by
    rw [List.length_flatten, List.length_flatten, List.map_map, List.map_map,
      ← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd, huniv]
    calc ∑ v, (List.length ∘ out) v
        = ∑ v, ∑ c, ((if ((graftedTree G reads).parent c).map Prod.fst = some v ∧
              kept G reads c = true then 1 else 0) +
            (if ((graftedTree G reads).parent c).map Prod.fst = some v ∧
              kept G reads c = false then 1 else 0)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Function.comp_apply, ← Multiset.coe_card, hout, LabelledForest.card_outLabels,
            Finset.card_filter]
          exact Finset.sum_congr rfl fun c _ => ite_eq_ite_add_ite _ _
      _ = ∑ v, ∑ c, (if ((graftedTree G reads).parent c).map Prod.fst = some v ∧
              kept G reads c = true then 1 else 0) +
            ∑ v, ∑ c, (if ((graftedTree G reads).parent c).map Prod.fst = some v ∧
              kept G reads c = false then 1 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ ∑ v, (List.length ∘ keptOut G reads out) v + (reads.map (errorTail G)).sum := by
          refine add_le_add (Finset.sum_le_sum fun v _ => ?_) ?_
          · rw [Function.comp_apply, ← Finset.card_filter]
            exact h2 v
          · rw [Finset.sum_comm, ← sum_not_kept G reads]
            exact Finset.sum_le_sum fun c _ => sum_ite_parent_le G reads _ _
  have h1 := runCount_le_of_sublist hsub
  omega

/-- **Average XBWT run excess per grafted read.** Let `G` be a word over a linearly ordered
alphabet and `reads` a nonempty list of reads aligned to `G`. Then every XBWT `L` of
`graftedTree G reads` has, per read, at most twice the average error tail more runs than the
count of `runCount_eq_of_isXBWT`:
`(runCount L - runCount ((bwt G.reverse).filter (· ≠ ⊥))) / |reads| ≤ 2 * meanErrorTail G reads`
in `ℚ`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (at most `2δ` additional runs per substring). -/
theorem runCount_sub_div_le_two_mul_meanErrorTail (hreads : reads ≠ []) {L : List α}
    (hL : (graftedTree G reads).IsXBWT L) :
    ((runCount L : ℚ) - runCount ((bwt G.reverse).filter (· ≠ ⊥))) / reads.length ≤
      2 * meanErrorTail G reads := by
  have h := runCount_le_of_isXBWT G reads hL
  have hpos : (0 : ℚ) < reads.length := by exact_mod_cast List.length_pos_iff.mpr hreads
  have hq : (runCount L : ℚ) ≤
      runCount ((bwt G.reverse).filter (· ≠ ⊥)) + 2 * ((reads.map (errorTail G)).sum : ℚ) := by
    exact_mod_cast h
  unfold meanErrorTail
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
  linarith

end Proofs

end Domains.Biology.ComputationalBiology.GraftedReadsXBWT
