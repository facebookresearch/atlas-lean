/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.DiploidPathGraph

/-!
# Tests for the diploid path graph of read bipartitions

Two alignment matrices over the alphabet `Bool` at every site. In `twoReads`, read `0` covers
both sites and read `1` only the second: `A_0 = {0}`, `A_1 = {0, 1}`, `A'_0 = {0}`, `A'_1 = ∅`, so
the graph has `1 + 2 + 2 + 4 + 1 = 10` vertices and `2 + 2 + 4 + 4 = 12` edges, within the bounds
`2 + 3 · 4 = 14` and `2 · 2 · 4 = 16`, and its `4` diploid paths are the `4` bipartitions of the
two reads. In `oneRead`, one read covers both sites, and the graph has `1 + 2 + 2 + 2 + 1 = 8`
vertices, exactly the bound `2 + 3 · 2`: a vertex for the one bipartition of the empty set
`A'_1` would exceed it. In `noSites`, with no reads and no sites, the graph has one vertex and no
edge.
-/

namespace Domains.Biology.ComputationalBiology.DiploidPathGraph

open Domains.Biology.ComputationalBiology.ReadAlignmentMatrix

/-- Two reads on two sites: read `0` shows `true` at both sites, read `1` shows `false` at the
second site and has a gap at the first. -/
def twoReads : AlignmentMatrix 2 2 fun _ => Bool where
  entry i j := if i = 1 ∧ j = 0 then none else some (decide (i = 0))
  exists_isSome_row := by decide
  exists_isSome_col := by decide

/-- One read showing `true` at both of two sites. -/
def oneRead : AlignmentMatrix 1 2 fun _ => Bool where
  entry _ _ := some true
  exists_isSome_row := by decide
  exists_isSome_col := by decide

/-- The active rows of `twoReads`: read `0` at both sites, read `1` at the second only, and none
beyond the last column. -/
example : twoReads.active 0 = {0} ∧ twoReads.active 1 = {0, 1} ∧ twoReads.active 2 = ∅ := by
  decide

/-- The active non-terminal rows of `twoReads`: read `0` at the first site, where it is not
terminal, and no read at the last column, where every active read is terminal. -/
example : twoReads.activeNonterminal 0 = {0} ∧ twoReads.activeNonterminal 1 = ∅ := by
  decide

/-- Compatibility of bipartitions: `({0}, {1})` and `({0}, ∅)` put read `0` on the same side,
`({0}, {1})` and `(∅, {0})` do not. -/
example : BipartitionsCompatible (({0}, {1}) : Finset (Fin 2) × Finset (Fin 2)) ({0}, ∅) ∧
    ¬ BipartitionsCompatible (({0}, {1}) : Finset (Fin 2) × Finset (Fin 2)) (∅, {0}) := by
  decide

/-- The alignment matrix with no reads and no sites. -/
def noSites : AlignmentMatrix 0 0 fun _ => Bool where
  entry i := Fin.elim0 i
  exists_isSome_row i := Fin.elim0 i
  exists_isSome_col j := Fin.elim0 j

/-- With no sites, the start and end vertices coincide: the diploid path graph has one vertex and
no edge, below the vertex bound `2 + (2 · 0 - 1) 2^0 = 2` of `ℕ` subtraction. -/
example : (diploidPathGraph noSites).1.card = 1 ∧ (diploidPathGraph noSites).2.card = 0 := by
  decide

/-- The diploid path graph of `twoReads` has `10` vertices and `12` edges. -/
example : (diploidPathGraph twoReads).1.card = 10 ∧ (diploidPathGraph twoReads).2.card = 12 := by
  decide

/-- The diploid path graph of `oneRead` has `8` vertices, which is the bound
`2 + (2n - 1) 2^maxCov` with `n = 2` and `maxCov = 1`. -/
example : (diploidPathGraph oneRead).1.card = 8 ∧
    2 + (2 * 2 - 1) * 2 ^ (Finset.univ.sup fun j : Fin 2 => (oneRead.active j).card) = 8 := by
  decide

/-- Non-vacuity: for `twoReads` the theorem gives a bijection from the diploid paths onto the
bipartitions of the two reads, of which there are `2 ^ 2 = 4`. -/
example : Set.BijOn (fun D : List (ℕ × Finset (Fin 2) × Finset (Fin 2)) =>
        (D.toFinset.biUnion fun x => x.2.1, D.toFinset.biUnion fun x => x.2.2))
      {D | D.head? = some (0, ∅, ∅) ∧ D.getLast? = some (2 * 2, ∅, ∅) ∧
        D.IsChain fun x y => (x, y) ∈ (diploidPathGraph twoReads).2}
      {B | B.1 ∪ B.2 = Finset.univ ∧ Disjoint B.1 B.2} ∧
    {B : Finset (Fin 2) × Finset (Fin 2) | B.1 ∪ B.2 = Finset.univ ∧ Disjoint B.1 B.2}.ncard =
      4 :=
  ⟨(diploidPathGraph_spec twoReads).1, (diploidPathGraph_spec twoReads).2.1⟩

end Domains.Biology.ComputationalBiology.DiploidPathGraph
