/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.StaticCosts
import Batteries.Util.ProofWanted

/-!
# A static upper bound for the optimal BST cost

The offline plan starts at the given strict tree on `Fin n`. The bound does not minimize
across initial trees or use a free preprocessing step. Positive-length sequences may pay
for one reshaping walk within the first access; the empty sequence has exact cost zero.

## References

- John Iacono, *In pursuit of the dynamic optimality conjecture*, §1, pp. 1–2,
  <https://arxiv.org/abs/1306.0207>, for the single-pointer model and offline benchmark;
  the fixed-initial-tree version here includes the cost of changing the starting tree.
- Quentin F. Stout and Bette L. Warren, *Tree Rebalancing in Optimal Time and Space*,
  Communications of the ACM 29(9), 1986, pp. 902–908, Tree-to-Vine, p. 904 and Figure 2,
  <https://web.eecs.umich.edu/~qstout/pap/CACM86.pdf>. In the present model the sweep
  charges each move separately from each rotation, and the reverse sweep uses legal
  moves and rotations rather than arbitrary pointer assignments.
-/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- From any strict tree on the `n > 0` keys, there is a root-to-root reshaping walk to
 a tree whose edge height is at most `Nat.log2 n`. Here `BinaryTree.height` counts nodes.
 One right-vine sweep uses at most `n - 1` right advances and `n - 1` pairs of one left
 move and one rotation. Both sweeps meet at the last key of the same vine; reversing the
 target's sweep uses one parent move per right advance and a right move plus a rotation
 per pair. Thus both sweeps together take at most `6 * (n - 1)` primitive operations. -/
theorem_wanted exists_log_height_reshape {n : ℕ} (start : Tree n) :
    ∃ target : Tree n, target.tree.height ≤ Nat.log2 n + 1 ∧
      ReshapesWithin start target (6 * (n - 1))

/-- If `cost` is the offline minimum from the given initial tree on the `n > 0` keys, it is
 at least the number `m` of requests and at most `m * (Nat.log2 n + 1) + 6 * (n - 1)`.
 Both inequalities include one unit per request. The additive budget is uniform in the
 initial tree and the request list. The exact empty-list cost is proved separately in
 `isOfflineMinimum_nil_iff`. -/
theorem_wanted isOfflineMinimum_static_bounds {n : ℕ} {start : Tree n}
    {requests : List (Fin n)} {cost : ℕ} (h : IsOfflineMinimum start requests cost) :
    requests.length ≤ cost ∧ cost ≤ requests.length * (Nat.log2 n + 1) + 6 * (n - 1)

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
