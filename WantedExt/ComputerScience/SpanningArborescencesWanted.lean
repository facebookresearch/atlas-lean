/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.Arborescence

namespace Cslib.Algorithms.Lean.Arborescence

open Function
open scoped BigOperators

/-- **Spanning arborescences and branchings.** For finite digraphs on a common vertex
 type, a branching is a subdigraph with at most one incoming arc per vertex and no directed
 cycle, allowing isolated vertices. A spanning out-arborescence has no incoming arc at its
 root, exactly one at every other vertex, and reaches every vertex from its root. Reversing
 arcs gives an in-arborescence: its root is a sink and every vertex reaches it. Equivalently,
 its arcs are exactly the non-root parent arcs of a map fixing the root whose iterates send
 every vertex to the root. The sum of arc costs is the sum of parent-arc costs excluding
 the root. Repeated adjacency entries contribute only once; the cost identity holds in any
 additive commutative monoid, including real-valued costs. The finite enumeration represents
 the page's finiteness assumption; no nonemptiness is required for an unrooted branching.

 Sources: Edmonds, "Optimum Branchings", J. Res. NBS 71B(4) (1967), Sections 1–2 and 4;
 Chu and Liu, "On the Shortest Arborescence of a Directed Graph", Scientia Sinica 14 (1965),
 Section I; Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency* (2003). -/
public theorem_wanted spanningArborescencesAndBranchings_spec
    {V C : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid C]
    (G H : DirectedAdjacency V) :
    (IsBranching G H none ↔
      (∀ u v, H.Edge u v → G.Edge u v) ∧
      (∀ u v w, H.Edge u w → H.Edge v w → u = v) ∧
      TopologicalSort.IsAcyclic H) ∧
    ∀ r : V,
      (IsBranching G H (some r) ↔
        (∀ u v, H.Edge u v → G.Edge u v) ∧
        (∀ v, ¬ H.Edge v r) ∧
        (∀ v, v ≠ r → ∃! u, H.Edge u v) ∧
        ∀ v, H.Reachable r v) ∧
      (IsBranching G.transpose H.transpose (some r) ↔
        (∀ u v, H.Edge u v → G.Edge u v) ∧
        (∀ v, ¬ H.Edge r v) ∧
        (∀ v, v ≠ r → ∃! u, H.Edge v u) ∧
        ∀ v, H.Reachable v r) ∧
      (IsBranching G.transpose H.transpose (some r) ↔
        ∃ p : V → V, p r = r ∧
          (∀ v, v ≠ r → G.Edge v (p v)) ∧
          (∀ v, ∃ n : Nat, (p^[n]) v = r) ∧
          (∀ u v, H.Edge u v ↔ u ≠ r ∧ p u = v) ∧
          ∀ c : V → V → C,
            (∑ v ∈ Finset.univ.erase r, c v (p v)) =
              ∑ e ∈ Finset.univ.filter
                (fun e : V × V => H.hasEdge e.1 e.2 = true), c e.1 e.2)

end Cslib.Algorithms.Lean.Arborescence
