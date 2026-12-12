/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

open PhylogeneticNetwork

-- Two reticulations precede the third: this is a counterexample for general networks only.
example : fiveLeafNetwork.Adj 7 9 ∧ fiveLeafNetwork.Adj 8 9 ∧
    degrees fiveLeafNetwork 7 = (2, 1) ∧ degrees fiveLeafNetwork 9 = (2, 1) := by decide

example : Nat.card ((Equiv.Perm (Fin 5)) ⧸
    Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) = 15 :=
  fiveLeaf_labelling_counterexample.2.2.2.2.1
