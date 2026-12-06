/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel

/-!
# A static upper bound for the optimal BST cost

Fix `n` and a strict initial tree on `Fin n`. For a request list `X` of length `m`
and an offline minimum cost `OPT` from that tree, `m ≤ OPT` and
`OPT ≤ m * (Nat.log2 n + 1) + 6 * (n - 1)`. The `6 * (n - 1)` term is the `O(n)`
reshaping budget, uniform in the initial tree and the request list. The empty
request list has exact minimum cost zero, proved separately in
`isOfflineMinimum_nil_iff`.

## References

- John Iacono, *In pursuit of the dynamic optimality conjecture*, §1,
  <https://arxiv.org/abs/1306.0207>, for the single-pointer model and offline benchmark.
- Quentin F. Stout and Bette L. Warren, *Tree Rebalancing in Optimal Time and Space*,
  Communications of the ACM 29(9), 1986, Tree-to-Vine, p. 904,
  <https://web.eecs.umich.edu/~qstout/pap/CACM86.pdf>, for the two-vine sweep.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- If `cost` is the offline minimum from the given initial tree on the `n > 0` keys, it is
at least the number `m` of requests and at most `m * (Nat.log2 n + 1) + 6 * (n - 1)`.
Both inequalities include one unit per request. The additive `6 * (n - 1)` budget counts
pointer moves as well as rotations and is uniform in the initial tree and the request
list. Keys in `Fin n` label `1, …, n` by `i ↦ i.val + 1`. See John Iacono, *In pursuit
of the dynamic optimality conjecture*, §1 (<https://arxiv.org/abs/1306.0207>). -/
theorem_wanted isOfflineMinimum_static_cost_bounds {n : ℕ} {start : Tree n}
    {requests : List (Fin n)} {cost : ℕ} (h : IsOfflineMinimum start requests cost) :
    requests.length ≤ cost ∧ cost ≤ requests.length * (Nat.log2 n + 1) + 6 * (n - 1)

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
