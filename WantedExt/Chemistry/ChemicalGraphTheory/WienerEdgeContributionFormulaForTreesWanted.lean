/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Wiener's edge-contribution formula for trees

The Wiener index of a finite tree, the sum of the distances over all unordered pairs of distinct
vertices, equals the sum over its edges of the product of the orders of the two components that
remain after deleting the edge.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Wiener's edge-contribution formula for trees.** Let $T$ be a finite tree on the vertex set
$\{0, \dots, n - 1\}$; a tree is connected, hence nonempty, so $n \ge 1$. Let
$W(T) = \sum_{\{u, v\}} d(u, v)$ be its Wiener index, the sum over unordered pairs of distinct
vertices of their path distance in $T$. Then:

* for every edge $e = uv$, the forest $T - e$ obtained by deleting $e$ and keeping every vertex
  has exactly two connected components, and the order $n_1(e)$ of the component containing $u$
  satisfies $1 \le n_1(e) \le n - 1$;
* with $n_2(e) = n - n_1(e)$, the order of the other component,

    $$W(T) = \sum_{e \in E(T)} n_1(e)\, n_2(e),$$

  each edge being counted once.

For $n = 1$ both sides are $0$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Theorem 2.1 and the remark after it, p. 329), crediting H. Wiener; H. Wiener, *Structural
determination of paraffin boiling points*, Journal of the American Chemical Society 69(1)
(1947) 17–20, https://doi.org/10.1021/ja01193a005 (not read; unverified). -/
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
