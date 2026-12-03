/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.DijkstraPriorityQueueCosts
public import Batteries.Util.ProofWanted

/-!
# Operation bound for indexed Dijkstra

See Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, 3rd ed., §24.3,
pp. 658–659 and 661–662. The bound concerns the queue client and its outside accesses, not a
particular queue's running time or the complexity of arithmetic on its weights.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue

/-- On a directed graph on `Fin n` with nonnegative endpoint weights, an indexed queue satisfying
`QueueCalls.Valid` gives a completed Dijkstra run with `n` insertions, `n` minimum extractions,
and one scan for each of the `m` adjacency entries
(including repetitions and loops), where `m = graph.adjacencyEntryCount`. There is at most one
strict decrease per scanned entry. Initial table writes and settlements give at most `2*n`
accesses, with at most a read and a write per scanned entry, excluding the final copy of the
distances. Vertex enumeration and adjacency lookups contribute `2*n` graph queries, and scanning
entries and reading weights contribute at most `2*m` more. Thus either outside counter is at most
`2*n + 2*m`. -/
public theorem_wanted runWithQueue_operation_bounds {Q : Type*} {n : ℕ} (ops : QueueCalls Q n)
    (key : Q → Fin n → Option (WithTop ℕ)) (hvalid : ops.Valid key)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ) (source : Fin n) :
    ∃ result : Result n, runWithQueue ops graph weight source = some result ∧
      result.counts.insertions = n ∧ result.counts.extractions = n ∧
      result.counts.scans = graph.adjacencyEntryCount ∧
      result.counts.decreases ≤ graph.adjacencyEntryCount ∧
      result.counts.tableQueries ≤ 2 * n + 2 * graph.adjacencyEntryCount ∧
      result.counts.graphQueries ≤ 2 * n + 2 * graph.adjacencyEntryCount

/-- For a queue satisfying `QueueCalls.Valid`, charge nonnegative prices $c_i,c_e,c_d$ for its
operations and one for each counted table or graph access. On a graph with $n$ vertices and $m$
adjacency entries, a completed run of `runWithQueue` has charge at most
$n(c_i+c_e)+m c_d+4n+4m$, excluding the final copy of the distances into the result. This bounds
the work in the same cost model if the aggregate queue cost is at most the sum of the operation
prices for this run, as with amortized prices valid from the initialized queue. -/
public theorem_wanted runWithQueue_chargedCost_le {Q : Type*} {n : ℕ} (ops : QueueCalls Q n)
    (key : Q → Fin n → Option (WithTop ℕ)) (hvalid : ops.Valid key)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ) (source : Fin n)
    (r : Result n) (h : runWithQueue ops graph weight source = some r) (ins ext dec : ℕ) :
    r.counts.chargedCost ins ext dec ≤
      n * (ins + ext) + graph.adjacencyEntryCount * dec + 4 * n + 4 * graph.adjacencyEntryCount

end Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue
