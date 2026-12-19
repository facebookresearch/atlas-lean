/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.WordTiling
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Prefix states for matching labeled target block occurrences

For one target tiling every block has an ID, its index in target order. A state stores
which IDs have been used to read a prefix of the source. Two successful orders of the
same IDs read **the same source prefix**: their lengths are fixed by the sum of the
block lengths. Thus one representative per subset suffices, also for repeated words.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.CommonPartition
open Finset

-- The solver constructs only indices in range.
/-- **Read the block words owned by a sequence of target occurrence IDs.** `pieces Q ids` lists the
blocks `Q.getD i []` for `i` in `ids`: a missing index gives the empty block, and a repeated index
reads the same block again.

Source: occurrence-labeled encoding of `MinimumCommonStringPartitionFeasible` here. -/
def pieces (Q : List (List ℕ)) (ids : List ℕ) := ids.map (fun i => Q.getD i [])

-- This predicate does not bound the IDs by the number of blocks; in the solver the subset is taken
-- from the range of actual target IDs. Different orders may cut the same prefix differently.
/-- **A subset record reads a prefix of the source and uses precisely its own IDs.**
`Fits A Q S ids` holds when `ids` has no repeated entry, its set of entries is `S`, and the blocks
it names (the empty word for an index `≥ Q.length`), concatenated in order, form a prefix of `A`.

Source: source-prefix invariant for the occurrence-subset recurrence here. -/
def Fits (A : List ℕ) (Q : List (List ℕ)) (S : Finset ℕ) (ids : List ℕ) :=
  ids.Nodup ∧ ids.toFinset = S ∧ (pieces Q ids).flatten <+: A

-- This dominance property permits discarding all but one order at a table entry.
/-- **Two prefix witnesses for one subset have identical concatenated text.** If `Fits A Q S l` and
`Fits A Q S q`, then the blocks of `l` and the blocks of `q` have the same concatenation.

Source: derived here (permutation-invariance of total length and equality of prefixes of that
length). -/
theorem prefix_agree {A Q S l q} (a : Fits A Q S l) (b : Fits A Q S q) :
    (pieces Q l).flatten = (pieces Q q).flatten := by
  have perm : l.Perm q := (List.perm_ext_iff_of_nodup a.1 b.1).mpr fun x => by
    simpa only [List.mem_toFinset] using (show x ∈ l.toFinset ↔ x ∈ q.toFinset by rw [a.2.1,b.2.1])
  have len := ((perm.map (fun i => Q.getD i [])).flatten).length_eq
  obtain ⟨u,hu⟩ := a.2.2; obtain ⟨v,hv⟩ := b.2.2
  have h := congrArg (List.take (pieces Q l).flatten.length) (hu.trans hv.symm)
  change (pieces Q l).flatten.length = (pieces Q q).flatten.length at len
  simpa [List.take_append,len] using h

/-- **Adjoin a fresh last occurrence to a predecessor.** If `i ∈ S`, `Fits A Q (S.erase i) ids`, and
the blocks of `ids` followed by block `i` form a prefix of `A`, then `Fits A Q S (ids ++ [i])`.

Source: derived here (marginal transition in the fixed-tiling subset recurrence). -/
theorem fits_snoc {A Q S i ids} (m : i ∈ S) (ok : Fits A Q (S.erase i) ids)
    (hit : (pieces Q ids).flatten ++ Q.getD i [] <+: A) : Fits A Q S (ids ++ [i]) := by
  have fresh : i ∉ ids := fun h => notMem_erase i S (ok.2.1 ▸ List.mem_toFinset.mpr h)
  refine ⟨List.nodup_append.mpr ⟨ok.1,by simp,?_⟩,?_,?_⟩
  · intro x hx y hy; obtain rfl : y = i := by simpa using hy
    exact fun e => fresh (e ▸ hx)
  · simp [ok.2.1,insert_erase m]
  · simpa [pieces] using hit

/-- **Remove the last occurrence of any competing prefix placement.** If `Fits A Q S (ids ++ [i])`,
then `i ∈ S`, `Fits A Q (S.erase i) ids`, and the blocks of `ids` followed by block `i` form a
prefix of `A`.

Source: derived here (last-piece decomposition of the source prefix). -/
theorem peel {A Q S i ids} (ok : Fits A Q S (ids ++ [i])) :
    i ∈ S ∧ Fits A Q (S.erase i) ids ∧ (pieces Q ids).flatten ++ Q.getD i [] <+: A := by
  obtain ⟨nd,eq,h⟩ := ok
  have ⟨sub,_,dis⟩ := List.nodup_append.mp nd
  have fresh : i ∉ ids := fun m => dis i m i (by simp) rfl
  have ins : insert i ids.toFinset = S := by simpa using eq
  have joined : (pieces Q ids).flatten ++ Q.getD i [] <+: A := by simpa [pieces] using h
  exact ⟨ins ▸ mem_insert_self ..,⟨sub,by rw [← ins,erase_insert (by simpa using fresh)],
    (List.prefix_append ..).trans joined⟩,joined⟩

end Cslib.Algorithms.Lean.CommonPartition
