/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
import CSLibExt.Bioinformatics.Indexing.SuffixArraySearch

/-!
# The predecessor-indexed height lemma for LCP arrays

The height at a text position is the longest-common-prefix length with its suffix's predecessor
in suffix-array order. This uses the previous row, unlike the successor-indexed scan in
`Kasai.lean`. Heights in consecutive text positions decrease by at most one when both
predecessors exist.

## Reference

T. Kasai, G. Lee, H. Arimura, S. Arikawa and K. Park, *Linear-Time Longest-Common-Prefix
Computation in Suffix Arrays and Its Applications*, CPM 2001, LNCS 2089, pp. 181–192,
§3.1, Theorem 1 (p. 185) and Facts 1–3. <https://doi.org/10.1007/3-540-48194-X_17>.
The paper uses one-based ranks and an end marker. Here ranks are zero-based, with the usual
lexicographic order in which a proper prefix comes first, and no end marker is needed.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SuffixArray

open Cslib.Bioinformatics.Indexing.SuffixArraySearch

variable {α : Type*} [LinearOrder α]

/-- The predecessor height at text position `i` is the LCP length of the suffix at `i` and its
immediate lexicographic predecessor. It is zero if `i` is out of range or has rank zero. -/
@[expose] def predecessorHeight (s : List α) (i : ℕ) : ℕ :=
  let sa := suffixArray s
  let r := sa.idxOf i
  if i < s.length ∧ 0 < r then lcp (suffix s i) (suffix s (sa.getD (r - 1) 0)) else 0

private theorem rank_lt_length {s : List α} {i : ℕ} (hi : i < s.length) :
    (suffixArray s).idxOf i < (suffixArray s).length :=
  List.idxOf_lt_length_of_mem (mem_suffixArray_iff.mpr hi)

private theorem getD_rank {s : List α} {i : ℕ} (hi : i < s.length) :
    (suffixArray s).getD ((suffixArray s).idxOf i) 0 = i := by
  rw [← List.getElem_eq_getD (h := rank_lt_length hi) 0, List.getElem_idxOf]

private theorem predecessorHeight_eq_lcp (s : List α) {i : ℕ} (hi : i < s.length)
    (hr : 0 < (suffixArray s).idxOf i) :
    predecessorHeight s i =
      lcp (suffix s i) (suffix s ((suffixArray s).getD ((suffixArray s).idxOf i - 1) 0)) := by
  simp [predecessorHeight, hi, hr]

private theorem getElem_adjLcp (s : List α) :
    ∀ (sa : List ℕ) (r : ℕ) (_ : r < (adjLcp s sa).length),
      (adjLcp s sa)[r] = lcp (suffix s (sa.getD r 0)) (suffix s (sa.getD (r + 1) 0))
  | [], r, hr => by simp [adjLcp] at hr
  | [_], r, hr => by simp [adjLcp] at hr
  | _ :: _ :: _, 0, _ => rfl
  | _ :: j :: rest, r + 1, hr =>
      getElem_adjLcp s (j :: rest) r (by simpa [adjLcp] using hr)

/-- For a valid position with positive rank `r`, the predecessor height is entry `r - 1` of the
adjacent LCP array. That entry compares rows `r - 1` and `r`, in that order. -/
theorem predecessorHeight_eq_getElem_lcpArray (s : List α) {i : ℕ} (hi : i < s.length)
    (hr : 0 < (suffixArray s).idxOf i) :
    predecessorHeight s i = (lcpArray s)[(suffixArray s).idxOf i - 1]'(by
      rw [lcpArray_length, ← suffixArray_length s]
      have := rank_lt_length hi
      omega) := by
  have hnext : (suffixArray s).idxOf i - 1 + 1 = (suffixArray s).idxOf i := by omega
  change predecessorHeight s i = (adjLcp s (suffixArray s))[(suffixArray s).idxOf i - 1]'(by
    rw [adjLcp_length]
    have := rank_lt_length hi
    omega)
  rw [predecessorHeight_eq_lcp s hi hr, getElem_adjLcp, hnext, getD_rank hi, lcp_comm]

private theorem suffix_getD_lt (s : List α) {r t : ℕ} (hrt : r < t)
    (ht : t < (suffixArray s).length) :
    suffix s ((suffixArray s).getD r 0) < suffix s ((suffixArray s).getD t 0) := by
  have hr := hrt.trans ht
  rw [← List.getElem_eq_getD (h := hr) 0, ← List.getElem_eq_getD (h := ht) 0]
  have hp := List.pairwise_map.mp (pairwise_suffix_suffixArray s)
  refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hp r t hr ht hrt) fun heq => ?_
  have hlen := congrArg List.length heq
  simp only [suffix_length] at hlen
  have hi := mem_suffixArray_iff.mp (List.getElem_mem (l := suffixArray s) hr)
  have hj := mem_suffixArray_iff.mp (List.getElem_mem (l := suffixArray s) ht)
  have heq' : (suffixArray s)[r] = (suffixArray s)[t] := by omega
  exact (ne_of_lt hrt) ((suffixArray_nodup s).getElem_inj_iff.mp heq')

private theorem rank_lt_of_suffix_lt (s : List α) {i j : ℕ} (hi : i < s.length)
    (hj : j < s.length) (hlt : suffix s i < suffix s j) :
    (suffixArray s).idxOf i < (suffixArray s).idxOf j := by
  by_contra! h
  rcases h.eq_or_lt with heq | hgt
  · have heq' : j = i := by rw [← getD_rank hi, ← getD_rank hj, heq]
    exact (ne_of_lt hlt) (congrArg (suffix s) heq'.symm)
  · have := suffix_getD_lt s hgt (rank_lt_length hi)
    rw [getD_rank hj, getD_rank hi] at this
    exact (not_lt_of_gt hlt) this

/-- **The height lemma for LCP arrays.** If `i` and `i + 1` are valid text positions and both have
positive suffix-array rank, the predecessor height at `i + 1` is at least the height at `i`
minus one, with subtraction truncated at zero.

For a height of at least two, dropping the common first symbol leaves the old predecessor
strictly before the next suffix, and their common prefix extends to the immediate predecessor
of that next suffix by lexicographic interval contiguity. Heights zero and one have a zero lower
bound, including when the old predecessor consists of the final symbol alone.

Source: Kasai et al., CPM 2001, §3.1, Theorem 1 and Facts 1–3. -/
theorem predecessorHeight_sub_one_le (s : List α) {i : ℕ} (hi : i < s.length)
    (hi' : i + 1 < s.length) (hr : 0 < (suffixArray s).idxOf i)
    (hr' : 0 < (suffixArray s).idxOf (i + 1)) :
    predecessorHeight s i - 1 ≤ predecessorHeight s (i + 1) := by
  rw [predecessorHeight_eq_lcp s hi hr, predecessorHeight_eq_lcp s hi' hr']
  let sa := suffixArray s
  let j := sa.getD (sa.idxOf i - 1) 0
  change lcp (suffix s i) (suffix s j) - 1 ≤
    lcp (suffix s (i + 1)) (suffix s (sa.getD (sa.idxOf (i + 1) - 1) 0))
  change 0 < sa.idxOf i at hr
  change 0 < sa.idxOf (i + 1) at hr'
  by_cases hsmall : lcp (suffix s i) (suffix s j) ≤ 1
  · have hz : lcp (suffix s i) (suffix s j) - 1 = 0 := by omega
    rw [hz]
    exact Nat.zero_le _
  have hri : sa.idxOf i < sa.length := rank_lt_length hi
  have hj : j < s.length := by
    have hrow : sa.idxOf i - 1 < sa.length := by omega
    rw [show j = sa.getD (sa.idxOf i - 1) 0 from rfl, ← List.getElem_eq_getD (h := hrow) 0]
    exact mem_suffixArray_iff.mp (List.getElem_mem hrow)
  have hj' : j + 1 < s.length := by
    have hlen := lcp_le_right (suffix s i) (suffix s j)
    rw [suffix_length] at hlen
    omega
  have hcons {p : ℕ} (hp : p < s.length) : suffix s p = s[p] :: suffix s (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hfirst : s[i] = s[j] := by
    by_contra hne
    rw [hcons hi, hcons hj, lcp, ite_eq_right hne] at hsmall
    exact hsmall (by decide)
  have htail : lcp (suffix s (i + 1)) (suffix s (j + 1)) =
      lcp (suffix s i) (suffix s j) - 1 := by
    rw [hcons hi, hcons hj, lcp, ite_eq_left hfirst, Nat.add_sub_cancel]
  have hshift : suffix s (j + 1) < suffix s (i + 1) := by
    have hlt := suffix_getD_lt s (show sa.idxOf i - 1 < sa.idxOf i by omega) hri
    rw [getD_rank hi] at hlt
    change suffix s j < suffix s i at hlt
    rw [hcons hj, hcons hi, hfirst] at hlt
    exact ((List.cons_lt_cons_iff.mp hlt).resolve_left (lt_irrefl _)).2
  have hrank : sa.idxOf (j + 1) < sa.idxOf (i + 1) := rank_lt_of_suffix_lt s hj' hi' hshift
  let x := suffix s (i + 1)
  let k := lcp x (suffix s (j + 1))
  let P := x.take k
  have hx : P <+: x := List.take_prefix _ _
  have hz : P <+: suffix s (j + 1) := by
    change x.take (lcp x (suffix s (j + 1))) <+: _
    rw [take_lcp_eq]
    exact List.take_prefix _ _
  -- The immediate predecessor's row lies between the two shifted suffixes' rows.
  have hy : P <+: suffix s (sa.getD (sa.idxOf (i + 1) - 1) 0) := by
    have hle : sa.idxOf (j + 1) ≤ sa.idxOf (i + 1) - 1 := by omega
    refine prefix_suffixArray_of_le_of_le s P hle (Nat.sub_le _ _)
      (by simpa using rank_lt_length hi') ?_ ?_
    · change P <+: suffix s ((suffixArray s).getD ((suffixArray s).idxOf (j + 1)) 0)
      rwa [getD_rank hj']
    · change P <+: suffix s ((suffixArray s).getD ((suffixArray s).idxOf (i + 1)) 0)
      rwa [getD_rank hi']
  have hk : P.length = k := by
    rw [List.length_take, Nat.min_eq_left (lcp_le_left _ _)]
  rw [← htail]
  refine le_lcp_iff.mpr ⟨Nat.le_min.mpr ⟨lcp_le_left _ _, ?_⟩, ?_⟩
  · simpa only [hk] using hy.length_le
  · simpa only [hk] using List.prefix_iff_eq_take.mp hy

end Cslib.Algorithms.Lean.SuffixArray
