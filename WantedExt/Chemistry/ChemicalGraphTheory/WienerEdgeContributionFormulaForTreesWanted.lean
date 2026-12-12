/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Wiener's edge-contribution formula for trees

The Wiener index of a finite tree, the sum of the distances over all unordered pairs of distinct
vertices, equals the sum over its edges of the product of the orders of the two components that
remain after deleting the edge.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Order of the component of an edge end after deleting the edge.** For a simple graph `T`
on `Fin n` and vertices `u v`, the number of vertices in the connected component containing `u`
of the graph `T - uv` obtained from `T` by deleting the single edge `s(u, v)` (all vertices are
kept). When `T` is a tree and `u`, `v` are adjacent, `T - uv` has exactly two components; this
is the order `n₁(e)` of the one containing `u`, and the other one has order `n₂(e) = n - n₁(e)`.

Sources: Harry Wiener, *Structural Determination of Paraffin Boiling Points*, Journal of the
American Chemical Society 69(1) (1947) 17–20, https://doi.org/10.1021/ja01193a005. -/
noncomputable def treeEdgeComponentOrder {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n) :
    ℕ :=
  Nat.card ((T.deleteEdges {s(u, v)}).connectedComponentMk u).supp

/-- **Wiener's edge-contribution formula for trees.** Let `T` be a finite tree on the vertex set
`Fin n`; a tree is connected, hence nonempty, so `n ≥ 1`. Its Wiener index
`W(T) = ∑_{{u, v} ⊆ V, u ≠ v} d(u, v)` is `wienerIndex T Finset.univ`: the sum, over the
unordered pairs of distinct vertices (listed as `u < v`), of the path distance in the subgraph
induced by all vertices, which is `T` itself. Then:

* for every edge `e = uv` the forest `T - e` has exactly two connected components, and the
  order `n₁(e)` of the component containing `u` (`treeEdgeComponentOrder T u v`) satisfies
  `1 ≤ n₁(e) ≤ n - 1`, so that every edge contributes at least `n - 1`;
* `W(T) = ∑_{e ∈ E} n₁(e) n₂(e)` with `n₂(e) = n - n₁(e)` the order of the other component,
  every edge being listed exactly once as an adjacent pair `u < v` (the summand does not depend
  on which end is called `u`).

For `n = 1` both sides are `0` (no pairs, no edges).

Sources: Harry Wiener, *Structural Determination of Paraffin Boiling Points*, Journal of the
American Chemical Society 69(1) (1947) 17–20, https://doi.org/10.1021/ja01193a005;
Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401. -/
public theorem_wanted wienerIndex_eq_sum_treeEdgeComponentOrder_mul (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    (∀ u v : Fin n, T.Adj u v →
      Nat.card (T.deleteEdges {s(u, v)}).ConnectedComponent = 2 ∧
        1 ≤ treeEdgeComponentOrder T u v ∧ treeEdgeComponentOrder T u v ≤ n - 1) ∧
      wienerIndex T Finset.univ =
        ∑ u : Fin n, ∑ v : Fin n,
          if u < v ∧ T.Adj u v then
            treeEdgeComponentOrder T u v * (n - treeEdgeComponentOrder T u v)
          else 0

end WantedExt.Chemistry.ChemicalGraphTheory
