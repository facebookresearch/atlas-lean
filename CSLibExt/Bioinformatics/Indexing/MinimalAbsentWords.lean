/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SuffixArraySearch
import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree
import Mathlib.Data.List.Infix
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union

/-!
# Minimal absent words from adjacent suffix-array entries

For a finite text over a linearly ordered alphabet, consider missing words of length at least two
whose nonempty proper contiguous factors all occur. Write such a word as `a :: s`. Its nonempty
tail `s` must occur: only then does the difference between the left contexts of `s.dropLast` and
`s` characterize the missing extension. The neighbors of each suffix-array row supply two
requested prefix lengths. Discard requests extending beyond the suffix before decoding; the
union over the surviving prefixes reports each word once.

This is the characterization and localization of Barton, Heliou, Mouchard and Pissis,
*Linear-time computation of minimal absent words using suffix array* (2014), Lemmas 1–2,
<https://doi.org/10.1186/s12859-014-0388-9>. The enumerator scans for contexts; the linear-time
stack implementation is not modeled here.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.MinimalAbsentWords

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.SuffixTree (isInfix_iff_exists_isPrefix_drop)
open SuffixArraySearch (saSearch saSearch_bounds saSearch_spec prefix_suffixArray_of_le_of_le)

variable {α : Type*}

/-- In a finite text `y`, `x` is a minimal absent word of length at least two if `x` does not
occur contiguously but every nonempty contiguous factor shorter than `x` occurs. -/
def IsMinimalAbsent (y x : List α) : Prop :=
  2 ≤ x.length ∧ ¬ (x <:+: y) ∧ ∀ v, v <:+: x → v ≠ [] → v.length < x.length → v <:+: y

/-- For a finite text `y` over an alphabet with decidable equality, the left contexts of a
pattern `s` are the symbols at positions `k < |y|` for which `s` starts at `k+1`. For empty `s`
the final symbol is included; there is no predecessor for an occurrence at position zero. -/
def leftContexts [DecidableEq α] (y s : List α) : Finset α :=
  (Finset.univ.filter (fun k : Fin y.length => s <+: y.drop (k.val + 1))).image (y.get ·)

/-- Over an alphabet with decidable equality, `a` precedes an occurrence of `s` in `y` exactly
when `a :: s` is a contiguous factor of `y`, including when `s` is empty. -/
theorem mem_leftContexts_iff [DecidableEq α] {y s : List α} {a : α} :
    a ∈ leftContexts y s ↔ a :: s <:+: y := by
  rw [isInfix_iff_exists_isPrefix_drop]
  simp only [leftContexts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hs, rfl⟩
    exact ⟨k, List.drop_eq_getElem_cons k.isLt ▸ List.cons_prefix_cons.mpr ⟨rfl, hs⟩⟩
  · rintro ⟨k, hk⟩
    have hlen := hk.length_le
    simp only [List.length_cons, List.length_drop] at hlen
    have h : k < y.length := by omega
    rw [List.drop_eq_getElem_cons h, List.cons_prefix_cons] at hk
    exact ⟨⟨k, h⟩, hk.2, hk.1.symm⟩

-- `a :: (u ++ [b])` is minimal absent from `y` exactly when it does not occur while `a :: u` and
-- `u ++ [b]` do.
theorem isMinimalAbsent_cons_append_iff {y u : List α} {a b : α} :
    IsMinimalAbsent y (a :: (u ++ [b])) ↔
      ¬ (a :: (u ++ [b]) <:+: y) ∧ (a :: u) <:+: y ∧ (u ++ [b]) <:+: y := by
  constructor
  · rintro ⟨_, hn, h⟩
    refine ⟨hn, h (a :: u) List.infix_append_left (by simp) (by simp), ?_⟩
    exact h _ (List.infix_cons List.infix_rfl) (by simp) (by simp)
  · rintro ⟨hn, hp, hs⟩
    refine ⟨by simp, hn, ?_⟩
    intro v hv _ hlen
    rcases List.infix_cons_iff.mp hv with h | h
    · rcases List.prefix_concat_iff.mp (show v <+: (a :: u) ++ [b] from h) with he | he
      · subst v
        simp at hlen
      · exact he.isInfix.trans hp
    · exact h.trans hs

-- For a word of length at least two, `IsMinimalAbsent` says that the word does not occur while the
-- word without its first letter and the word without its last letter do.
theorem isMinimalAbsent_iff {y x : List α} (h : 2 ≤ x.length) :
    IsMinimalAbsent y x ↔ ¬ (x <:+: y) ∧ x.tail <:+: y ∧ x.dropLast <:+: y := by
  obtain _ | ⟨a, s⟩ := x
  · simp at h
  have hs : s ≠ [] := by
    rintro rfl
    simp at h
  obtain ⟨u, b, rfl⟩ : ∃ u b, s = u ++ [b] :=
    ⟨_, _, (List.dropLast_concat_getLast hs).symm⟩
  rw [isMinimalAbsent_cons_append_iff, List.tail_cons, List.dropLast_cons_of_ne_nil (by simp),
    List.dropLast_concat]
  tauto

/-- For a nonempty suffix `s` over an alphabet with decidable equality, `a :: s` is minimal
absent from `y` exactly when `s` occurs in `y` and `a` precedes its longest proper prefix but
never `s` itself. The occurrence of `s` is required even when its proper prefix is empty. -/
theorem isMinimalAbsent_cons_iff [DecidableEq α] {y s : List α} {a : α} (hs : s ≠ []) :
    IsMinimalAbsent y (a :: s) ↔
      s <:+: y ∧ a ∈ leftContexts y s.dropLast \ leftContexts y s := by
  obtain ⟨u, b, rfl⟩ : ∃ u b, s = u ++ [b] :=
    ⟨_, _, (List.dropLast_concat_getLast hs).symm⟩
  rw [isMinimalAbsent_cons_append_iff, Finset.mem_sdiff, List.dropLast_concat, mem_leftContexts_iff,
    mem_leftContexts_iff]
  exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩

variable [LinearOrder α]

/-- On an in-range suffix-array row of a finite linearly ordered text, return the suffix start
and one plus the left (`false`) or right (`true`) LCP, using zero for a missing neighbor.
The requested length can exceed the remaining suffix. -/
def neighborWindow (y : List α) (slot : Fin y.length × Bool) : ℕ × ℕ :=
  let i := slot.1.val
  let k := if slot.2 then i + 1 else i
  ((suffixArray y).getD i 0, (0 :: lcpArray y).getD k 0 + 1)

/-- For a finite text over a linearly ordered alphabet, the candidate `(start, length)` pairs
come from each actual suffix-array row. Use one plus its LCP with either neighbor (zero at an
outer boundary); discard lengths extending past the text rather than truncating the prefix.
Both sides of one row can give the same pair. Different rows have different starts, but can spell
the same tail and yield the same decoded word when the same letter is prepended. -/
def candidateSlots (y : List α) : Finset (ℕ × ℕ) :=
  (Finset.univ.image (neighborWindow y)).filter (fun q => q.1 + q.2 ≤ y.length)

/-- For any finite text `y` over a linearly ordered alphabet, at most twice its length many
bounded `(start, length)` pairs survive the two neighbor tests. -/
theorem card_candidateSlots_le (y : List α) : (candidateSlots y).card ≤ 2 * y.length := by
  calc
    _ ≤ _ := Finset.card_filter_le _ _
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]

theorem adj_entry (y : List α) (ps : List ℕ) (i : ℕ) (hi : i + 1 < ps.length) :
    (adjLcp y ps).getD i 0 = lcp (suffix y (ps.getD i 0)) (suffix y (ps.getD (i + 1) 0)) := by
  induction i generalizing ps with
  | zero =>
    obtain _ | ⟨p, _ | ⟨q, ps⟩⟩ := ps <;> simp_all [adjLcp, List.getD]
  | succ i ih =>
    obtain _ | ⟨p, _ | ⟨q, ps⟩⟩ := ps <;> simp only [List.length_nil, List.length_cons] at hi
    · omega
    · omega
    · exact ih (q :: ps) (by simp only [List.length_cons]; omega)

private abbrev row (y : List α) (r : ℕ) := suffix y ((suffixArray y).getD r 0)

private theorem interiorCut {y : List α} {i : ℕ} (hi : i + 1 < y.length) :
    (0 :: lcpArray y).getD (i + 1) 0 = lcp (row y i) (row y (i + 1)) :=
  adj_entry y (suffixArray y) i (by simpa only [suffixArray_length] using hi)

-- Two lists that start with `u`, one continuing with `b` and the other not, have longest common
-- prefix `u`.
theorem lcp_boundary {u x z : List α} {b : α} (hx : u ++ [b] <+: x)
    (hz : u <+: z) (hn : ¬ (u ++ [b] <+: z)) : lcp x z = u.length := by
  have hu := (List.prefix_append u [b]).trans hx
  apply le_antisymm
  · by_contra! h
    apply hn
    apply List.prefix_iff_eq_take.mpr
    apply (List.prefix_iff_eq_take.mp hx).trans
    apply take_eq_of_le_lcp
    simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt h
  · exact le_lcp_iff.mpr ⟨le_min hu.length_le hz.length_le,
      (List.prefix_iff_eq_take.mp hu).symm.trans (List.prefix_iff_eq_take.mp hz)⟩

-- Every position of a text is the entry of some row of its suffix array.
theorem rank_of_pos {y : List α} {p : ℕ} (hp : p < y.length) :
    ∃ r < y.length, (suffixArray y).getD r 0 = p := by
  obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp (mem_suffixArray_iff.mpr hp)
  exact ⟨r, by simpa only [suffixArray_length] using hr, by
    simpa only [List.getElem_eq_getD 0] using he⟩

private theorem inside_rank {y s : List α} (hs : s ≠ []) (hy : s <:+: y) :
    ∃ r < y.length, s <+: row y r := by
  obtain ⟨p, hp⟩ := isInfix_iff_exists_isPrefix_drop.mp hy
  have hlen := hp.length_le
  rw [List.length_drop] at hlen
  have hpos := List.length_pos_iff.mpr hs
  obtain ⟨r, hr, he⟩ := rank_of_pos (y := y) (p := p) (by omega)
  refine ⟨r, hr, ?_⟩
  change s <+: y.drop ((suffixArray y).getD r 0)
  rwa [he]

private abbrev HasWindow (y s : List α) :=
  ∃ (r : Fin y.length) (d : Bool), s <+: row y r ∧ (neighborWindow y (r, d)).2 = s.length

private theorem left_boundary {y u : List α} {b : α} {i : ℕ} (hi : i + 1 < y.length)
    (hin : u ++ [b] <+: row y (i + 1)) (hu : u <+: row y i) (hout : ¬ (u ++ [b] <+: row y i)) :
    HasWindow y (u ++ [b]) := by
  refine ⟨⟨i + 1, hi⟩, false, hin, ?_⟩
  change (0 :: lcpArray y).getD (i + 1) 0 + 1 = (u ++ [b]).length
  rw [interiorCut hi, lcp_comm, lcp_boundary hin hu hout, List.length_append, List.length_singleton]

private theorem right_boundary {y u : List α} {b : α} {i : ℕ} (hi : i + 1 < y.length)
    (hin : u ++ [b] <+: row y i) (hu : u <+: row y (i + 1))
    (hout : ¬ (u ++ [b] <+: row y (i + 1))) : HasWindow y (u ++ [b]) := by
  refine ⟨⟨i, by omega⟩, true, hin, ?_⟩
  change (0 :: lcpArray y).getD (i + 1) 0 + 1 = (u ++ [b]).length
  rw [interiorCut hi, lcp_boundary hin hu hout, List.length_append, List.length_singleton]

private theorem crossing {y u : List α} {b : α} {r t : ℕ} (hr : r < y.length)
    (ht : t < y.length) (hin : u ++ [b] <+: row y r) (hu : u <+: row y t)
    (hout : ¬ (u ++ [b] <+: row y t)) : HasWindow y (u ++ [b]) := by
  let s := u ++ [b]
  let lo := (saSearch y s).1
  let hi := (saSearch y s).2
  have spec (j : ℕ) (hj : j < y.length) : lo ≤ j ∧ j < hi ↔ s <+: row y j :=
    saSearch_spec y s j hj
  have ⟨hlr, hrh⟩ := (spec r hr).mpr hin
  have hnh := mt (spec t ht).mp hout
  have hb : hi ≤ y.length := (saSearch_bounds y s).2
  have hur := (List.prefix_append u [b]).trans hin
  by_cases htl : t < lo
  · obtain ⟨i, he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : lo ≠ 0)
    have hinside := (spec (i + 1) (by omega)).mp ⟨by omega, by omega⟩
    apply left_boundary (by omega) hinside
    · exact prefix_suffixArray_of_le_of_le y u (by omega : t ≤ i) (by omega) hr hu hur
    · exact mt (spec i (by omega)).mpr (by omega)
  · obtain ⟨i, he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : hi ≠ 0)
    have hinside := (spec i (by omega)).mp ⟨by omega, by omega⟩
    apply right_boundary (by omega) hinside
    · exact prefix_suffixArray_of_le_of_le y u (by omega : r ≤ i + 1) (by omega) ht hur hu
    · exact mt (spec (i + 1) (by omega)).mpr (by omega)

private theorem hasWindow_of_ends {y u : List α} {a b : α}
    (hn : ¬ (a :: (u ++ [b]) <:+: y)) (hp : a :: u <:+: y) (hs : u ++ [b] <:+: y) :
    HasWindow y (u ++ [b]) := by
  obtain ⟨r, hr, hin⟩ := inside_rank (by simp) hs
  obtain ⟨p, hp⟩ := isInfix_iff_exists_isPrefix_drop.mp hp
  have hlen := hp.length_le
  simp only [List.length_cons, List.length_drop] at hlen
  have hpos : p < y.length := by omega
  rw [List.drop_eq_getElem_cons hpos, List.cons_prefix_cons] at hp
  by_cases hnext : p + 1 < y.length
  · obtain ⟨t, ht, he⟩ := rank_of_pos hnext
    apply crossing hr ht hin
    · change u <+: y.drop ((suffixArray y).getD t 0)
      rw [he]
      exact hp.2
    · intro hx
      change u ++ [b] <+: y.drop ((suffixArray y).getD t 0) at hx
      rw [he] at hx
      apply hn
      apply isInfix_iff_exists_isPrefix_drop.mpr
      refine ⟨p, ?_⟩
      rw [List.drop_eq_getElem_cons hpos, List.cons_prefix_cons]
      exact ⟨hp.1, hx⟩
  · have hzero : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    by_cases h : [] ++ [b] <+: row y 0
    · exact ⟨⟨0, by omega⟩, false, h, rfl⟩
    · exact crossing hr (by omega : 0 < y.length) hin List.nil_prefix h

/-- For a minimal absent word `a :: s` of length at least two in a finite linearly ordered
text `y`, some in-range suffix-array row and one of its two neighboring LCP slots spell `s`.
The requested prefix fits the suffix, so the equality does not rely on truncation. -/
theorem exists_neighborWindow {y s : List α} {a : α} (h : IsMinimalAbsent y (a :: s)) :
    ∃ (r : Fin y.length) (d : Bool), let q := neighborWindow y (r, d)
      q.1 + q.2 ≤ y.length ∧ q.2 = s.length ∧ (y.drop q.1).take q.2 = s := by
  have hs : s ≠ [] := by
    rintro rfl
    exact absurd h.1 (by simp)
  obtain ⟨u, b, rfl⟩ : ∃ u b, s = u ++ [b] := ⟨_, _, (List.dropLast_concat_getLast hs).symm⟩
  obtain ⟨hn, hp, hs⟩ := isMinimalAbsent_cons_append_iff.mp h
  obtain ⟨r, d, hpre, he⟩ := hasWindow_of_ends hn hp hs
  refine ⟨r, d, ?_, he, ?_⟩
  · change (suffixArray y).getD r 0 + (neighborWindow y (r, d)).2 ≤ y.length
    rw [he]
    have hlen := hpre.length_le
    simp only [row, suffix_length, List.length_append, List.length_singleton] at hlen ⊢
    omega
  · rw [he]
    exact (List.prefix_iff_eq_take.mp hpre).symm

/-- For a finite text over a linearly ordered alphabet, enumerate decoded words by prepending
each letter of the left-context difference to each bounded neighbor prefix. Taking the union
removes duplicates, including words obtained from different occurrences of the same prefix. -/
def enumerate (y : List α) : Finset (List α) :=
  (candidateSlots y).biUnion fun q =>
    let s := (y.drop q.1).take q.2
    ((leftContexts y s.dropLast) \ (leftContexts y s)).image (fun a => a :: s)

private theorem slot_spec {y : List α} {q : ℕ × ℕ} (hq : q ∈ candidateSlots y) :
    0 < q.2 ∧ q.1 + q.2 ≤ y.length := by
  obtain ⟨hq, hb⟩ := Finset.mem_filter.mp hq
  obtain ⟨rd, _, rfl⟩ := Finset.mem_image.mp hq
  exact ⟨Nat.zero_lt_succ _, hb⟩

/-- For every finite text `y` and word `x` over a linearly ordered alphabet, the decoded
enumerator reports `x` exactly when `x` has length at least two, is absent from `y`, and every
nonempty proper contiguous factor of `x` occurs in `y`. No alphabet-size bound is required. -/
theorem mem_enumerate_iff {y x : List α} : x ∈ enumerate y ↔ IsMinimalAbsent y x := by
  constructor
  · intro hx
    obtain ⟨q, hq, hw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpos, hbound⟩ := slot_spec hq
    have hne : (y.drop q.1).take q.2 ≠ [] := by
      apply List.length_pos_iff.mp
      simp only [List.length_take, List.length_drop]
      omega
    apply (isMinimalAbsent_cons_iff hne).mpr
    exact ⟨isInfix_iff_exists_isPrefix_drop.mpr ⟨q.1, List.take_prefix _ _⟩, ha⟩
  · intro hx
    obtain _ | ⟨a, s⟩ := x
    · exact absurd hx.1 (by simp)
    obtain ⟨r, d, hb, _, he⟩ := exists_neighborWindow hx
    refine Finset.mem_biUnion.mpr ⟨neighborWindow y (r, d), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(r, d), Finset.mem_univ _, rfl⟩, hb⟩
    · have hs : s ≠ [] := by
        rintro rfl
        exact absurd hx.1 (by simp)
      exact Finset.mem_image.mpr ⟨a, he ▸ ((isMinimalAbsent_cons_iff hs).mp hx).2, congrArg _ he⟩

/-- For any text `y` over a finite linearly ordered alphabet, the number of distinct decoded
minimal absent words of length at least two is at most twice `|y|` times the alphabet size.
This counts words, not the operations of enumeration. -/
theorem card_enumerate_le [Fintype α] (y : List α) :
    (enumerate y).card ≤ 2 * y.length * Fintype.card α := by
  let pairs := (candidateSlots y) ×ˢ (Finset.univ : Finset α)
  let decode (z : (ℕ × ℕ) × α) := z.2 :: (y.drop z.1.1).take z.1.2
  have sub : enumerate y ⊆ pairs.image decode := by
    intro x hx
    obtain ⟨q, hq, hw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨(q, a), Finset.mk_mem_product hq (Finset.mem_univ a), rfl⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ pairs.card := Finset.card_image_le
    _ = (candidateSlots y).card * Fintype.card α := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (card_candidateSlots_le y)

/-- For a nonempty text consisting of `n` copies of a letter `a` from a linearly ordered
alphabet, the only minimal absent word of length at least two is `n+1` copies of `a`. -/
theorem enumerate_replicate (a : α) {n : ℕ} (hn : 0 < n) :
    enumerate (List.replicate n a) = {List.replicate (n + 1) a} := by
  ext x
  rw [mem_enumerate_iff, Finset.mem_singleton]
  constructor
  · intro h
    have hem : x = List.replicate x.length a := by
      apply List.eq_replicate_length.mpr
      intro c hc
      have hlen := h.1
      have hv := h.2.2 [c] ((List.singleton_infix_iff _ _).mpr hc) (by simp)
        (by simp only [List.length_singleton]; omega)
      exact List.eq_of_mem_replicate ((List.singleton_infix_iff _ _).mp hv)
    have hgt : n < x.length := by
      by_contra! hle
      exact h.2.1 (List.infix_replicate_iff.mpr ⟨hle, hem⟩)
    have hle : x.length ≤ n + 1 := by
      by_contra! hlt
      let v := List.replicate (n + 1) a
      have hv : v <:+: x := hem ▸ List.infix_replicate_iff.mpr
        ⟨by simpa only [v, List.length_replicate] using hlt.le, by simp [v]⟩
      have hshort : v.length < x.length := by simpa only [v, List.length_replicate] using hlt
      have := (h.2.2 v hv (by simp [v]) hshort).length_le
      simp only [v, List.length_replicate] at this
      omega
    exact hem.trans (by rw [show x.length = n + 1 by omega])
  · rintro rfl
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro h
      have := h.length_le
      simp only [List.length_replicate] at this
      omega
    · intro v hv _ hlt
      exact List.infix_replicate_iff.mpr
        ⟨by simpa only [List.length_replicate, Nat.lt_succ_iff] using hlt,
          (List.infix_replicate_iff.mp hv).2⟩

end Cslib.Bioinformatics.Indexing.MinimalAbsentWords
