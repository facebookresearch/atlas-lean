/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.NetworkSkeletonEnumeration

open PhylogeneticNetwork

example : reticulations fiveLeafNetwork 0 = 3 := by decide

-- The three incoming-edge choices remain independent even outside the tree-child class.
example : Nat.card {T : Digraph (Fin 15) // T ≤ fiveLeafNetwork ∧ T.IsRootedTree 0} = 8 := by
  rw [card_spanning_skeletons _ _ fiveLeaf_labelling_counterexample.1]
  decide
