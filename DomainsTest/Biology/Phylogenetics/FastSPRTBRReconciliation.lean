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
    ¬ (((grafts (leaf 0) [] (node (leaf 0) (leaf 1 : PlaneTree ℕ))).map clades).preorder).Nodup := by
  decide

end Phylogenetics.ReconciliationSearch.Tests
