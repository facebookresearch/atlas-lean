/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Tree.GeneralizedNNI

/-!
# Robinson–Foulds bounds on generalized nearest-neighbor interchange distance

Source: K. Jahn, N. Beerenwinkel and L. Zhang, “The Bourque distances for mutation trees
of cancers”, Definition 1 and Propositions 2–3, <https://doi.org/10.1186/s13015-021-00188-3>.
-/

namespace SimpleGraph.NodeLabeledTree

/-- For unrooted trees with a distinct label at every vertex and the same finite label set,
half the number of unshared edge splits is a lower bound on the minimum number of generalized
interchanges. The full number is an upper bound, strict when the labeled trees differ. On the
diagonal both distances are zero. The upper bound also asserts that a finite walk exists. -/
public theorem_wanted gnniDist_rf_bounds {L : Type*} [Fintype L] (S T : Tree L) :
    (rfDist S T : ℕ∞) ≤ 2 * gnniDist S T ∧ gnniDist S T ≤ rfDist S T ∧
      (S ≠ T → gnniDist S T < rfDist S T)

end SimpleGraph.NodeLabeledTree
