/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NA.BuchiKosarajuEmptiness
public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StronglyConnectedComponents

open Cslib.BuchiKosarajuEmptiness

/-- Kosaraju's algorithm computes exactly the strongly connected components of a finite
 directed graph, in topological order of its condensation. `DirectedAdjacency` supplies a
 complete vertex enumeration, encoding finiteness; vertices have decidable equality and a
 hash function, with Boolean equality agreeing with equality.

`kosarajuSCCs` computes `DepthFirstSearch.decreasingFinishAll graph`, runs DFS on
`graph.transpose` with roots in that order, retaining the visited set across roots, and splits
its preorder at forest roots. Each search from an unvisited root produces one component.
The resulting blocks form an SCC partition, their condensation is acyclic, and an edge from
block `i` to block `j` implies `i ≤ j`.

Sources: M. Sharir, "A Strong-Connectivity Algorithm and its Applications in Data Flow
Analysis", Computers & Mathematics with Applications 7(1) (1981), 67–72; T. H. Cormen,
C. E. Leiserson, R. L. Rivest and C. Stein, Introduction to Algorithms, 3rd ed., MIT Press
(2009), §22.5. -/
public theorem_wanted kosarajuSCCs_condensation_order {V : Type*}
    [BEq V] [Hashable V] [LawfulBEq V] [DecidableEq V] (graph : DirectedAdjacency V) :
    IsSCCPartition graph (kosarajuSCCs graph) ∧
      CondensationAcyclic graph (kosarajuSCCs graph) ∧
      ∀ (i j : Nat) (hi : i < (kosarajuSCCs graph).length)
        (hj : j < (kosarajuSCCs graph).length),
        ∀ u ∈ (kosarajuSCCs graph)[i], ∀ v ∈ (kosarajuSCCs graph)[j],
          graph.Edge u v → i ≤ j

end Cslib.Algorithms.Lean.StronglyConnectedComponents
