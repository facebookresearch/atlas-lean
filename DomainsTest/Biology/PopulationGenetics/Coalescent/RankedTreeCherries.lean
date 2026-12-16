/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

-- This test module exports no declarations.
set_option linter.privateModule false

-- The series starts at two leaves; the one-leaf tree is not assigned a term.
example : PowerSeries.coeff 0 series = 0 := by simp [series]
example : PowerSeries.coeff 1 series = 0 := by simp [series]

-- The ranked comb has twice the mass of the balanced shape. Uniform ranked shapes would
-- instead give one half each; the uniform unrooted four-leaf model always has two cherries.
example : mass 4 1 = 2 / 3 ∧ mass 4 2 = 1 / 3 := by decide +kernel

example : mass 1 0 = 1 ∧ mass 2 1 = 1 ∧ mass 2 0 = 0 ∧ mass 3 1 = 1 := by decide +kernel

-- At four leaves the joint equality test compares the entire ranked shapes.
example : coincidence 2 = 1 ∧ coincidence 3 = 1 ∧ coincidence 4 = 5 / 9 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [coincidence_eq_matchCount 2, show matchCount 2 = 180 by decide +kernel,
    show Fintype.card (RankedHistory (2 + 2)) = 18 by rw [card_rankedHistory]; rfl]
  norm_num

-- Two five-leaf histories first form cherries {0,1} and {2,3}. Next either merge those
-- cherries with each other or merge the first cherry with leaf 4.
private def pair {n : ℕ} (a b : Fin n) (hab : a ≠ b) : LineagePair n :=
  ⟨{a, b}, Finset.card_pair hab⟩

private def fiveLeaves (mergeCherries : Bool) : RankedHistory 5
  | ⟨0, _⟩ => pair (n := 5) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 4) 1 2 (by decide)
  | ⟨2, _⟩ => if mergeCherries then pair (n := 3) 0 1 (by decide) else pair (n := 3) 0 2 (by decide)
  | ⟨3, _⟩ => pair (n := 2) 0 1 (by decide)
  | ⟨k + 4, hk⟩ => False.elim (by omega)

example : (fiveLeaves true).cherries = 2 ∧ (fiveLeaves false).cherries = 2 := by decide +kernel

example : (fiveLeaves true).rankedTreeShape ≠ (fiveLeaves false).rankedTreeShape := by
  intro h
  exact (by decide +kernel : (fiveLeaves true).fMatrix ≠ (fiveLeaves false).fMatrix)
    (congrArg RankedTreeShape.fMatrix h)

example : ((PowerSeries.coeff 4 series).coeff 2 : ℝ) = 1 / 3 := by
  rw [coeff_series 4 2 (by decide), randomJoining_cherries,
    show mass 4 2 = 1 / 3 by decide +kernel]
  norm_num

/-! ### Distinct blocks and relabeling -/

open scoped Pointwise

-- Independent reference: collect the two-leaf blocks one partition at a time,
-- as opposed to filtering the union of all partitions.
private def twoLeafReference {n : ℕ} : List (Finset (Finset (Fin n))) → Finset (Finset (Fin n))
  | [] => ∅
  | S :: Ss => S.filter (fun B => B.card = 2) ∪ twoLeafReference Ss

private theorem twoLeafReference_eq {n : ℕ} (L : List (Finset (Finset (Fin n)))) :
    blocksOfCard 2 L = twoLeafReference L := by
  induction L with
  | nil => simp [blocksOfCard, twoLeafReference]
  | cons S Ss ih =>
    rw [twoLeafReference, ← ih]
    simp [blocksOfCard, Finset.filter_union]

-- Compatibility holds for every labeled history, not just the enumerated small sizes.
example {n : ℕ} (h : RankedHistory n) : h.cherries = (twoLeafReference (partitionsOf h)).card :=
  congrArg Finset.card (twoLeafReference_eq (partitionsOf h))

-- The former pitchfork reference selected the three-leaf blocks after taking the union.
example {n : ℕ} (L : List (Finset (Finset (Fin n)))) :
    blocksOfCard 3 L = (L.toFinset.biUnion id).filter (fun B => B.card = 3) := rfl

-- After two cherries form, {0,1} persists while {2,3} merges with {4}.
-- The three-leaf block {2,3,4} then persists while {5} and {6} merge.
private def ranks : List (Finset (Finset (Fin 7))) :=
  [{{0, 1}, {2, 3}, {4}, {5}, {6}}, {{0, 1}, {2, 3, 4}, {5}, {6}},
   {{0, 1}, {2, 3, 4}, {5, 6}}]

example : blocksOfCard 2 ranks = {{0, 1}, {2, 3}, {5, 6}} ∧
    blocksOfCard 3 ranks = {{2, 3, 4}} := by decide +kernel

-- Swap one leaf across two blocks; test the transported blocks, not just their counts.
example : blocksOfCard 2 (ranks.map (Equiv.swap (0 : Fin 7) 4 • ·)) =
    {{4, 1}, {2, 3}, {5, 6}} ∧
    blocksOfCard 3 (ranks.map (Equiv.swap (0 : Fin 7) 4 • ·)) = {{2, 3, 0}} := by
  rw [blocksOfCard_relabel, blocksOfCard_relabel]
  decide +kernel
