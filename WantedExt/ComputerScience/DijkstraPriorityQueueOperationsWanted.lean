/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.DijkstraPriorityQueueCosts

/-!
# Dijkstra's priority-queue operations
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue

/-- **Dijkstra's queue-operation and total-cost bounds.** On a finite directed adjacency-list
graph with `n` vertices, a source, and nonnegative natural-number endpoint weights, every valid
indexed minimum queue completes the client with at most `n` insertions, at most `n` extractions,
and at most `m` strict decreases, where `m = graph.adjacencyEntryCount` counts arcs with
multiplicity, including loops and repeated entries. Table and graph queries together cost at
most `4 * (n + m)`, giving an explicit uniform `O(n + m)` bound.

For nonnegative natural-number operation prices `ins`, `ext`, and `dec`, the charged cost is
at most `n * (ins + ext) + m * dec + 4 * (n + m)`. The same bound applies to total work whenever
the aggregate queue work is bounded by the sum of these operation charges for this initialized
run; thus valid amortized prices suffice. Each counted table or graph access has unit cost.
Counts exclude the final distance-vector copy and do not separately charge weight arithmetic.
The source `Fin n` supplies the standard nonempty-vertex-set condition. Unreachable vertices
are inserted with infinite keys and their adjacency lists are still scanned.

Sources: E. W. Dijkstra, "A Note on Two Problems in Connexion with Graphs",
*Numerische Mathematik* 1 (1959), pp. 269–271; T. H. Cormen, C. E. Leiserson, R. L. Rivest,
and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press (2009), §24.3, pp. 658–662.
The statement uses the existing `runWithQueue`, `QueueCalls.Valid`, and `Counts.chargedCost`
model. -/
theorem_wanted runWithQueue_operation_cost_bounds {Q : Type*} {n : ℕ}
    (ops : QueueCalls Q n) (key : Q → Fin n → Option (WithTop ℕ)) (hvalid : ops.Valid key)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ) (source : Fin n) :
    ∃ result : Result n, runWithQueue ops graph weight source = some result ∧
      result.counts.insertions ≤ n ∧
      result.counts.extractions ≤ n ∧
      result.counts.decreases ≤ graph.adjacencyEntryCount ∧
      result.counts.tableQueries + result.counts.graphQueries ≤
        4 * (n + graph.adjacencyEntryCount) ∧
      ∀ ins ext dec : ℕ,
        result.counts.chargedCost ins ext dec ≤
          n * (ins + ext) + graph.adjacencyEntryCount * dec +
            4 * (n + graph.adjacencyEntryCount) ∧
        ∀ queueWork : ℕ,
          queueWork ≤ result.counts.insertions * ins + result.counts.extractions * ext +
            result.counts.decreases * dec →
          queueWork + result.counts.tableQueries + result.counts.graphQueries ≤
            n * (ins + ext) + graph.adjacencyEntryCount * dec +
              4 * (n + graph.adjacencyEntryCount)

end Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue
