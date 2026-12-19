/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Matching
public import CSLibExt.Complexity.NPComplete.MinimumCommonStringPartitionDefs
import Mathlib.Data.List.MinMax

/-!
# Exact minimum common string partition with occurrence witnesses

Cut the target word into nonempty consecutive blocks, and match those disjoint target
occurrences to successive pieces of the source. A per-tiling subset table does not try
all block permutations. Select a successful tiling with minimum cardinality. Duplicate
letters and duplicate block words remain distinguished by their original target IDs.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPartition
open List.WordTiling MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

/-- **Candidate certificate data for a common partition.** A list `target` of words and a list
`order` of indices, with no condition imposed; `Represents A B w` is what makes `w` a common
partition of `A` and `B`.

Source: defined here (occurrence-resolved witness for the common-partition model). -/
structure Witness where
  /-- **Block words, intended as the cut of the target in its order.**

Source: defined here (target cut in the occurrence certificate). -/
  target : List (List ℕ)
  /-- **Block indices, intended as the order in which the target blocks spell the source.**

Source: defined here (block occurrence matching in the certificate). -/
  order : List ℕ
  deriving DecidableEq, Repr

/-- **Exact input-level interpretation of a certificate.** `Represents A B w` holds when `w.target`
consists of nonempty words concatenating to `B` (`Tiles B w.target`), `w.order` is a permutation of
`0, …, w.target.length - 1`, and the blocks of `w.target` read in the order `w.order` concatenate to
`A`.

Source: defined here (refinement of the existing block-list common-partition predicate). -/
@[expose] def Represents (A B : List ℕ) (w : Witness) :=
  Tiles B w.target ∧ w.order.Perm (List.range w.target.length) ∧
    (pieces w.target w.order).flatten = A

private def options (A B : List ℕ) := (tilings B).filterMap fun Q =>
  (matchOne A Q).map (fun ids => Witness.mk Q ids)

-- One part of the answer is a permutation of indices, not merely a block multiset; the empty pair
-- has the zero-block partition.
/-- **Compute a minimum number of blocks and both matched cuts, or report `none` for unrelated
strings.** If `A` is a permutation of `B`, `solve A B` returns `(k, w)`, where `w` is the first
candidate, in the order of `tilings B`, with least number of blocks `k = w.target.length` among
the tilings `Q` of `B` into nonempty blocks for which `matchOne A Q` succeeds, with `w.order` the
indices it returns; otherwise it returns `none`.

Source: A. Goldstein, P. Kolman and J. Zheng, *Minimum Common String Partition Problem: Hardness and
Approximations*, authors' preprint (August 2004), abstract; §1, p. 2, for the objective; also in
*Electronic Journal of Combinatorics* (2005). The exact cut/subset search is derived here. -/
def solve (A B : List ℕ) : Option (ℕ × Witness) :=
  if A.Perm B then
    ((options A B).minOn? (fun w => w.target.length)).map (fun w => (w.target.length,w))
  else none

private theorem option_valid {A B w} (m : w ∈ options A B) : Represents A B w := by
  obtain ⟨Q,cut,ret⟩ := List.mem_filterMap.mp m
  obtain ⟨ids,matchOk,rfl⟩ := Option.map_eq_some_iff.mp ret
  exact ⟨(mem_tilings ..).mp cut,(matchOne_spec A Q).2 ids matchOk⟩

private theorem compare {A B : List ℕ} {P Q : List (List ℕ)} (pa : P.flatten = A)
    (qb : Q.flatten = B) (perm : Q.Perm P) :
    ∃ w ∈ options A B, w.target.length ≤ P.length := by
  let keep := fun b : List ℕ => !b.isEmpty; let D := Q.filter keep; let C := P.filter keep
  have dt : Tiles B D := qb ▸ (trim Q).1
  have cf : C.flatten = A := (trim P).1.1.trans pa
  have cp : C.Perm D := perm.symm.filter _
  obtain ⟨ids,h⟩ := Option.isSome_iff_exists.mp ((matchOne_spec A D).1.mpr ⟨C,cp,cf⟩)
  refine ⟨⟨D,ids⟩,List.mem_filterMap.mpr ⟨D,(mem_tilings ..).mpr dt,by simp [h]⟩,?_⟩
  exact cp.length_eq.symm.le.trans (trim P).2

-- Competitors with empty blocks are included: deleting their empty blocks preserves both words and
-- the matching multiplicities while never raising the cost.
/-- **Existence, attainment and global minimality against arbitrary common partitions.** `solve A B`
returns a value exactly when `A` is a permutation of `B`. If it returns `(k, w)`, then
`Represents A B w`, `w.target` has `k` blocks, and every pair of block lists `P`, `Q` with
`P.flatten = A`, `Q.flatten = B` and `Q` a permutation of `P` (empty blocks allowed) has at least
`k` blocks.

Source: `MinimumCommonStringPartitionFeasible` and exact fixed-tiling matching here. -/
theorem solve_spec (A B : List ℕ) : ((solve A B).isSome ↔ A.Perm B) ∧
    ∀ k w, solve A B = some (k,w) → Represents A B w ∧ w.target.length = k ∧
      ∀ P Q : List (List ℕ), P.flatten = A → Q.flatten = B → Q.Perm P → k ≤ P.length := by
  by_cases eq : A.Perm B
  · let sing := fun x : ℕ => [x]
    have fa (l : List ℕ) : (l.map sing).flatten = l := by induction l <;> simp [sing, *]
    obtain ⟨v,vm,_⟩ := compare (fa A) (fa B) (eq.symm.map sing)
    have ne := List.ne_nil_of_mem vm; let win := (options A B).minOn (fun w => w.target.length) ne
    have ret : solve A B = some (win.target.length,win) := by
      rw [solve,ite_eq_left eq,List.minOn?_eq_some_minOn ne]; rfl
    rw [ret]; refine ⟨⟨fun _ => eq,fun _ => rfl⟩,?_⟩; rintro k w h; cases h
    refine ⟨option_valid List.minOn_mem,rfl,?_⟩; intro P Q pa qb perm
    obtain ⟨u,m,le⟩ := compare pa qb perm
    exact (List.apply_minOn_le_of_mem (f := fun w : Witness => w.target.length) m).trans le
  · simp [solve,eq]

-- A common partition itself implies the anagram condition, so no extra well-formedness assumption
-- is needed.
/-- **Thresholding the attained number of blocks gives the feasibility predicate.** For all `A`, `B`
and `K`, `solve A B` returns some `(k, w)` with `k ≤ K` if and only if
`MinimumCommonStringPartitionFeasible (A, B, K)` holds.

Source: `CSLibExt/Complexity/NPComplete/MinimumCommonStringPartitionDefs.lean`. -/
theorem budget_iff (A B : List ℕ) (K : ℕ) : (∃ k w, solve A B = some (k,w) ∧ k ≤ K) ↔
    MinimumCommonStringPartitionFeasible (A,B,K) := by
  obtain ⟨present,spec⟩ := solve_spec A B; constructor
  · rintro ⟨k,w,ret,le⟩; obtain ⟨⟨tiles,pm,spells⟩,sz,_⟩ := spec k w ret
    refine ⟨pieces w.target w.order,w.target,spells,tiles.1,(pieces_perm pm).symm,?_⟩
    exact (pieces_perm pm).length_eq.le.trans (sz.le.trans le)
  · rintro ⟨P,Q,pa,qb,perm,le⟩; have related : A.Perm B :=
      ((List.Perm.of_eq pa.symm).trans perm.symm.flatten).trans (List.Perm.of_eq qb)
    obtain ⟨⟨k,w⟩,ret⟩ := Option.isSome_iff_exists.mp (present.mpr related)
    exact ⟨k,w,ret,((spec _ _ ret).2.2 _ _ pa qb perm).trans le⟩

end Cslib.Algorithms.Lean.CommonPartition
