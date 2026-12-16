/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition
public import MathlibExt.Data.List.BlockOffsets

/-!
# Paired half-open intervals in the two original strings

For each block in source order, report the starting source position, the starting target
position and the common length. The target position is obtained from the *assigned block
ID* and not by searching for the first equal substring. Distinct source occurrences are
therefore matched to disjoint target intervals even when their words are identical.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPartition
open List.WordTiling

-- This merely reads the supplied witness: a repeated target ID reuses an interval. The positivity,
-- bounds and disjointness theorems require `Represents`.
/-- **Paired original positions for a source block.** For the source position `j` with
`i = w.order[j]`, `span w j` is the triple
`(offset (pieces w.target w.order) j, offset w.target i, len)` (source start, target start, length,
zero-based), where `len` is the length of block `i` of `w.target`, or `0` when
`i ≥ w.target.length`.

Source: defined here (cumulative cut lengths evaluated at the occurrence IDs of the certificate). -/
@[expose] def span (w : Witness) (j : Fin w.order.length) : ℕ × ℕ × ℕ :=
  let i := w.order.get j
  (offset (pieces w.target w.order) j.val,offset w.target i,(w.target.getD i []).length)

-- No pair needs a tie breaker on repeated block values once its target occurrence ID is known.
/-- **List of paired half-open intervals, in source order.** `spans w` lists `span w j` for
`j = 0, …, w.order.length - 1`.

Source: offset reconstruction from the matched cuts here. -/
@[expose] def spans (w : Witness) := List.ofFn (span w)

private theorem target_bound {A B w} (h : Represents A B w) (j : Fin w.order.length) :
    w.order.get j < w.target.length := List.mem_range.mp (h.2.1.mem_iff.mp (List.get_mem ..))

/-- **Each matched pair has positive length, lies fully inside both original strings, and extracts
identical words there.** For a witness `w` with `Represents A B w` and each source position `j`, if
`span w j = (a, b, len)`, then `0 < len`, `a + len ≤ A.length`, `b + len ≤ B.length`, and `A` and
`B` have the same `len` letters starting at `a` and at `b` respectively.

Source: `WordTiling.slice` at both positions of the occurrence certificate. -/
theorem span_spec {A B w} (h : Represents A B w) (j : Fin w.order.length) :
    let (a,b,len) := span w j
    0 < len ∧ a+len ≤ A.length ∧ b+len ≤ B.length ∧ (A.drop a).take len = (B.drop b).take len := by
  let P := pieces w.target w.order; let i := w.order.get j
  have left : j.val < P.length := by simp [P,pieces]
  have right : i < w.target.length := target_bound h j
  have word : w.target.getD i [] = w.target[i] := by simp [List.getElem?_eq_getElem right]
  have read : P[j.val] = w.target[i] := by
    simp only [P,pieces,List.getElem_map]; exact word
  have pos := List.length_pos_iff.mpr (h.1.2 _ (List.getElem_mem right))
  change 0 < (w.target.getD i []).length ∧ offset P j.val + (w.target.getD i []).length ≤ A.length ∧
    offset w.target i + (w.target.getD i []).length ≤ B.length ∧
    (A.drop (offset P j.val)).take (w.target.getD i []).length =
      (B.drop (offset w.target i)).take (w.target.getD i []).length
  rw [word]
  have qa := endpoint_le P j left; have qb := endpoint_le w.target i right
  have src := slice P j left; have dst := slice w.target i right
  rw [read,show P.flatten = A from h.2.2] at qa src; rw [h.1.1] at qb dst
  exact ⟨pos,qa,qb,src.trans dst.symm⟩

-- This does not follow from checking equal substrings independently without an occurrence
-- permutation.
/-- **For a represented pair of words, different source blocks use disjoint target intervals.** For
a witness `w` with `Represents A B w` and source positions `j ≠ k`, the target intervals
`[b, b + len)` of `span w j` and `span w k` are disjoint; they may touch at their endpoints.

Source: derived here (distinct target IDs and cumulative block boundaries). -/
theorem target_disjoint {A B w} (h : Represents A B w) {j k : Fin w.order.length} (ne : j ≠ k) :
    let (_,a,len) := span w j; let (_,b,wid) := span w k
    a+len ≤ b ∨ b+wid ≤ a := by
  have nd := h.2.1.nodup_iff.mpr List.nodup_range
  have diff : w.order.get j ≠ w.order.get k := fun e => ne (nd.get_inj_iff.mp e)
  have bound (r : Fin w.order.length) := target_bound h r
  have ordered (r s : Fin w.order.length) (lt : w.order.get r < w.order.get s) :
      offset w.target (w.order.get r) + (w.target.getD (w.order.get r) []).length ≤
        offset w.target (w.order.get s) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (bound r)]; simp only [Option.getD_some]
    rw [← offset_succ _ _ (bound r)]; exact offset_mono _ lt
  rcases Nat.lt_or_gt_of_ne diff with lt|gt
  · exact Or.inl (ordered j k lt)
  · exact Or.inr (ordered k j gt)

end Cslib.Algorithms.Lean.CommonPartition
