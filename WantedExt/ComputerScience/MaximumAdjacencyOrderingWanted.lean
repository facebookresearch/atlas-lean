/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.MaximumAdjacencyOrdering

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Graph

/-- **Maximum adjacency orderings produce pendent pairs.** On a finite vertex set with at
least two elements, let `f` be a symmetric submodular real set function and `order` an ordering
of all vertices. If each successive vertex minimizes
`f (prefix ∪ {v}) - f {v}` among the remaining vertices, its penultimate and last vertices
`pendent.1` and `pendent.2` are distinct and form a pendent pair: `{pendent.2}` minimizes `f`
over all subsets containing `pendent.2` and excluding `pendent.1`.

The hypothesis `IsMaximumAdjacencyOrdering` includes symmetry, the existing `IsSubmodular`
predicate, the greedy comparisons, and the identification of the final pair. The equivalence
`Fin (n + 2) ≃ V` expresses finiteness and the lower bound of two vertices. The first vertex
is arbitrary and ties are allowed; no normalization or nonnegativity of `f` is required.

For an undirected graph with symmetric nonnegative real edge weights `w`, specialize to
`f = MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity w`.
By `isMaximumAdjacencyOrdering_cutCapacity_iff`, the greedy comparisons then say that each
vertex maximizes total edge weight to the prefix. The last singleton is a minimum cut
separating the final two vertices.

Sources: M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4)
(1997), 585–591, §2; M. Queyranne, "Minimizing Symmetric Submodular Functions",
Mathematical Programming 82 (1998), 3–12, pendent-pair subroutine. -/
public theorem_wanted isMaximumAdjacencyOrdering_pendentPair
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (pendent : V × V)
    (hMA : IsMaximumAdjacencyOrdering f order pendent) :
    pendent.1 ≠ pendent.2 ∧
      ∀ S : Finset V, pendent.2 ∈ S → pendent.1 ∉ S → f {pendent.2} ≤ f S

end Cslib.Algorithms.Lean.Graph
