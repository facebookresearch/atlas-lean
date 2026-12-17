/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.FastSPRTBRReconciliation

/-! # Examples for fixed-cut reconciliation search -/

@[expose] public section

namespace Phylogenetics.ReconciliationSearch.Tests

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (leaf node)

-- Four species paths in a balanced binary species tree; gene copies 0 and 2
-- share a species, as do copies 1 and 5, and copies 3 and 6.
private def species : ℕ → Finset ℕ
  | 0 | 2 => {0, 2}
  | 1 | 5 => {1, 4}
  | 3 | 6 => {0, 3}
  | _ => {1, 5}

private def moved : PlaneTree ℕ := node (leaf 0) (node (leaf 1) (node (leaf 2) (leaf 3)))
private def residual : PlaneTree ℕ := node (leaf 4) (node (leaf 5) (leaf 6))

-- When both children map to the parent, loss is zero, not two.
example : localCost .duplicationLoss Finset.card ({1, 4} : Finset ℕ) {1, 4} = 1 := by decide

-- One child stays at the parent, the other lies two edges below it.
example : localCost .duplicationLoss Finset.card (∅ : Finset ℕ) {1, 4} = 3 := by decide

private def spr (k : Model) := regraftScores k Finset.card (summary k Finset.card species moved).1
  (score k Finset.card species 6 (node moved residual)) (cache k Finset.card species residual)

example : (spr .duplication).preorder = [3, 3, 3, 4, 4] := by decide
example : (spr .duplicationLoss).preorder = [10, 10, 10, 13, 13] := by decide
example : (spr .deepCoalescence).preorder = [7, 7, 7, 7, 7] := by decide

-- Changing the rooting really improves the last two optima.
example : bestTBR .duplication Finset.card species 6 moved residual = 3 := by decide
example : bestTBR .duplicationLoss Finset.card species 6 moved residual = 9 := by decide
example : bestTBR .deepCoalescence Finset.card species 6 moved residual = 6 := by decide

-- The update can be negative; restoring an integer score must not truncate at zero.
example : edgeDelta .duplication Finset.card (σ := Finset ℕ) false {0, 2} {0, 3} {1, 4} = -1 := by
  decide

example : (cuts [] (leaf 0 : PlaneTree ℕ)).length = 0 := rfl
example : ((grafts moved [] (leaf 4)).visits, (rootings moved).visits) = (1, 7) := rfl
example : ((grafts moved [] residual).siteGraph).IsRootedTree ⟨[], rfl⟩ :=
  Survey.siteGraph_isRootedTree _

-- Distinct gene identifiers, not distinct species images, make the spanning traversal injective.
example : (((grafts moved [] residual).map clades).preorder).Nodup :=
  regraft_topologies_nodup _ _ (by decide)

example :
    ¬ (((grafts (leaf 0) [] (node (leaf 0) (leaf 1 : PlaneTree ℕ))).map clades).preorder).Nodup :=
  by decide

-- Exhaustively rescoring the ten cuts of this six-gene tree gives SPR minima (2,6,4)
-- and TBR minima (2,5,3) on the same four species. The first SPR cut alone gives (3,10,4).
private def six : PlaneTree ℕ :=
  node (leaf 0) (node (leaf 1) (node (node (leaf 2) (node (leaf 3) (leaf 4))) (leaf 5)))

private def reported (m : Neighborhood) (k : Model) :=
  let ans := searchNeighborhood m k Finset.card species 6 six
  (ans.1.map (fun p => (p.2, score k Finset.card species 6 p.1)), ans.2)

-- Expose the library minimum's list equations before using kernel reduction.
example : reported .spr .duplication = (some (2, 2), 70) ∧
    reported .spr .duplicationLoss = (some (6, 6), 70) ∧
    reported .spr .deepCoalescence = (some (4, 4), 70) ∧
    reported .tbr .duplication = (some (2, 2), 100) ∧
    reported .tbr .duplicationLoss = (some (5, 5), 100) ∧
    reported .tbr .deepCoalescence = (some (3, 3), 100) := by
  simp only [reported, searchNeighborhood, six, cuts, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.minOn?_cons, List.minOn?_nil, Option.elim_none,
    Option.elim_some, minOn_eq_ite, List.sum_cons, List.sum_nil]
  decide

example : searchNeighborhood .spr .duplication Finset.card species 6 (leaf 0) = (none, 0) := by
  simp [searchNeighborhood, cuts]

example : searchNeighborhood .tbr .deepCoalescence Finset.card species 6 (leaf 0) = (none, 0) := by
  simp [searchNeighborhood, cuts]

end Phylogenetics.ReconciliationSearch.Tests
