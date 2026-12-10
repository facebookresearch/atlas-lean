/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Number of convex colorings of a rooted binary tree

A `k`-state character on the leaves of a rooted phylogenetic tree `T` with `n` leaves is a
partition of the leaf set into `k` nonempty classes (colors, up to renaming). It is *convex*
(homoplasy-free) when the coloring can be extended to some internal vertices so that each color
class induces a connected rooted subgraph. Let `p_k(T)` be the number of convex `k`-colorings of
the leaves and `p(T) = ∑_{k ≥ 1} p_k(T)`.

**Theorem** (Alexeev and Alekseyev 2016, Theorem 1 in Section 2.1, quoting Steel 1992): if `T`
is a rooted binary tree with `n` leaves, then `p_k(T) = C(2n-k-1, k-1)` for `1 ≤ k ≤ n`, and
`p(T) = F_{2n-1}` where `F_m` is the `m`-th Fibonacci number (`F_1 = F_2 = 1`). Both numbers
depend only on `n`, not on the topology of `T`.

Trees are planar drawings (`PlaneTree`), the repository's notion of rooted binary tree: every
rooted binary phylogenetic tree (`RootedBinaryTree`, the quotient of drawings by swaps of
children) has such a drawing. Colors up to renaming are `Finpartition`s of the leaf set.
Convexity (`IsConvexPartition`) says each block extends to a connected vertex set, with the
extensions pairwise disjoint; this is the page's extension formulation, with disjointness across
blocks made explicit. The counts are `convexColoringCount` (`p_k`) and `convexColoringTotal`
(`p`, summed over `k ≤ n`; the `k = 0` summand vanishes on the nonempty leaf set of a tree).
`Nat.fib m` agrees with the page's `F_m` for `m ≥ 1` (`fib 0 = 0`, `fib 1 = fib 2 = 1`).
The topology-independence remark is context, not stated.

Sources: N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
arXiv:1602.02841 (2016), doi:10.48550/arXiv.1602.02841, Theorem 1 (Section 2.1); published
version: Lecture Notes in Computer Science 9797 (2016), 560-572,
doi:10.1007/978-3-319-42634-1_45. M. Steel, "The complexity of reconstructing trees from
qualitative characters and subtrees", Journal of Classification 9 (1992), 91-116, Proposition 1.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ConvexColoringsShared
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type} [DecidableEq α]

/-- **Number of convex colorings** (Alexeev and Alekseyev 2016, Theorem 1, quoting Steel
1992, Proposition 1): a rooted binary tree with `n ≥ 1` distinctly labeled leaves has exactly
`C(2n-k-1, k-1)` convex `k`-colorings for every `1 ≤ k ≤ n`, and exactly the Fibonacci number
`F_{2n-1}` (`F_1 = F_2 = 1`) of convex colorings in total.

Source: Alexeev and Alekseyev (2016), Theorem 1. -/
public theorem_wanted convexColoringCount_eq_choose_and_total_eq_fib (t : PlaneTree α) (n : ℕ)
    (hNodup : t.leaves.Nodup) (hn : (leafFinset t).card = n) (hn1 : 1 ≤ n) :
    (∀ k, 1 ≤ k → k ≤ n → convexColoringCount t k = (2 * n - k - 1).choose (k - 1)) ∧
    convexColoringTotal t = Nat.fib (2 * n - 1)

end WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
