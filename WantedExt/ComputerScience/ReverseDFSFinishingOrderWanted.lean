/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort

/-! # Topological sorting by reverse DFS finishing order -/

namespace Cslib.Algorithms.Lean.DepthFirstSearch

universe u

/-- The whole-graph decreasing DFS finish order is a topological order exactly when the
directed graph is acyclic. In particular, the graph is acyclic exactly when it admits a
topological order. `DirectedAdjacency` supplies a duplicate-free enumeration of every vertex,
so finiteness is already part of the model. Adjacency lists may contain repeated entries,
and a self-loop counts as a directed cycle.

Sources: T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
Algorithms*, 3rd ed., MIT Press, 2009, §22.4, Theorem 22.12 and the observation that a
cyclic graph has no topological sort; R. E. Tarjan, *Depth-First Search and Linear Graph
Algorithms*, SIAM Journal on Computing 1(2), 1972, pp. 146–160. -/
theorem_wanted isTopologicalOrder_decreasingFinishAll_iff_isAcyclic_and_exists
    {V : Type u} [DecidableEq V] [Hashable V] (adj : DirectedAdjacency V) :
    (TopologicalSort.IsTopologicalOrder adj (decreasingFinishAll adj) ↔
      TopologicalSort.IsAcyclic adj) ∧
      (TopologicalSort.IsAcyclic adj ↔
        ∃ order : List V, TopologicalSort.IsTopologicalOrder adj order)

end Cslib.Algorithms.Lean.DepthFirstSearch
