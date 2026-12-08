/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Tree.GeneralizedNNI

/-! # Generalized NNI distance on node-labeled trees -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.GeneralizedNNIDistanceWanted

/-- For finite trees with exactly one distinct label at every vertex, generalized
nearest-neighbour interchange distance lies between half the Robinson–Foulds distance
and the Robinson–Foulds distance, with a strict upper bound for distinct trees.
Interchanges are allowed at every edge, including pendant edges. Robinson–Foulds
distance counts unordered edge bipartitions once. The finite upper bound also
asserts that every pair of trees is connected by a sequence of interchanges.

Uses `SimpleGraph.NodeLabeledTree.Tree`, `SimpleGraph.NodeLabeledTree.gnniDist` and
`SimpleGraph.NodeLabeledTree.rfDist`.

Source: K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation
trees of cancers", Algorithms for Molecular Biology 16 (2021), Definition 1 and
the gNNI–RF proposition, https://doi.org/10.1186/s13015-021-00188-3. -/
public theorem_wanted gnniDist_rf_bounds {L : Type*} [Fintype L]
    (S T : SimpleGraph.NodeLabeledTree.Tree L) :
    (SimpleGraph.NodeLabeledTree.rfDist S T : ℕ∞) ≤
      2 * SimpleGraph.NodeLabeledTree.gnniDist S T ∧
      SimpleGraph.NodeLabeledTree.gnniDist S T ≤
        (SimpleGraph.NodeLabeledTree.rfDist S T : ℕ∞) ∧
      (S ≠ T → SimpleGraph.NodeLabeledTree.gnniDist S T <
        (SimpleGraph.NodeLabeledTree.rfDist S T : ℕ∞))

end WantedExt.Biology.GeneralizedNNIDistanceWanted
