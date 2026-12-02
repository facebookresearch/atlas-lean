/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.IndexedMinQueue.Basic
public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency

/-!
# Indexed-queue operation counts for Dijkstra

This is the repeated-insertion adjacency-list client from Cormen, Leiserson, Rivest and Stein,
*Introduction to Algorithms*, 3rd ed., §24.3, pp. 658–659 and 661–662. It counts calls to an
indexed queue, not the primitive work inside those calls. The scan count is the number of
adjacency-list entries inspected, including repeated entries, loops, and entries of unreachable
vertices whose infinite keys are extracted. Unlike the dense Dijkstra model, the client never
scans all vertices to find a minimum. The existing binary indexed minimum queue provides one
executable instance, but neither the call counts nor their prices are tied to it.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue

open Cslib.Algorithms.Lean.IndexedMinQueue (IndexedMinQueue)

universe u

/-- The counts of repeated insertions, minimum extractions, strict key decreases, and out-neighbor
entries scanned, together with accesses to the tentative-distance and settled table and to the
input graph. An adjacency list is fetched once per extraction and its entries count with
multiplicity, including loops. Graph accesses also include enumerated vertices and edge weights.
Copying out the final distances is not part of these counts. -/
public structure Counts where
  /-- Calls inserting a new vertex into the queue. -/
  insertions : ℕ := 0
  /-- Calls extracting the minimum, without an extra empty-queue probe. -/
  extractions : ℕ := 0
  /-- Calls lowering the key of an unsettled vertex strictly. -/
  decreases : ℕ := 0
  /-- Entries scanned in the lists of extracted vertices. -/
  scans : ℕ := 0
  /-- Table reads and writes during initialization and the rounds, excluding the final copy of
  the distances into `Result.distance`. -/
  tableQueries : ℕ := 0
  /-- Vertex entries, adjacency-list lookups and entries, and edge-weight queries. -/
  graphQueries : ℕ := 0
  deriving DecidableEq, Repr

/-- Charge prices $c_i$, $c_e$, $c_d$ for insertions, extractions and decreases, and one for each
counted table or graph access. The charge is $I c_i + E c_e + D c_d + T + G$ on counts
$(I,E,D,T,G)$. The final distance copy is not included, and the prices do not describe internal
work for any particular queue. -/
@[expose] public def Counts.chargedCost (c : Counts) (ins ext dec : ℕ) : ℕ :=
  c.insertions * ins + c.extractions * ext + c.decreases * dec + c.tableQueries + c.graphQueries

/-- Result of the indexed client: the final tentative distances (with `⊤` representing infinity)
and the operation counts of the run that produced them. -/
public structure Result (n : ℕ) where
  /-- One distance entry for each vertex. -/
  distance : Vector (WithTop ℕ) n
  /-- Queue calls and outside accesses made by the client. -/
  counts : Counts

/-- The three queue calls used by this client, with a starting empty queue. The key type `WithTop ℕ`
represents natural distances and infinity. An absent result reports failure. This is a parameter
of the operation-counting client, not an implementation or a cost model for queues. -/
public structure QueueCalls (Q : Type u) (n : ℕ) where
  /-- The initial empty queue. -/
  empty : Q
  /-- Insert a vertex together with its initial key. -/
  insert : Q → Fin n → WithTop ℕ → Option Q
  /-- Return the key and identity of a minimum and the queue with that identity removed. -/
  extractMin : Q → Option ((WithTop ℕ × Fin n) × Q)
  /-- Replace the key of a present vertex with a strictly smaller finite key. -/
  decreaseKey : Q → Fin n → ℕ → Option Q

/-- A queue representation implements the calls used by Dijkstra. `key q v = none` means that
`v` is absent; `some ⊤` means that it is present with an infinite key. Insertion of an absent
vertex succeeds and updates its key only. A nonempty queue returns and removes a vertex with
minimum key, allowing any tie breaking. A valid strict decrease succeeds and affects only the
chosen vertex. No guarantee is needed for invalid calls that this client never makes. -/
public structure QueueCalls.Valid {Q : Type u} {n : ℕ} (ops : QueueCalls Q n)
    (key : Q → Fin n → Option (WithTop ℕ)) : Prop where
  /-- No vertex is initially present. -/
  empty_key : ∀ v, key ops.empty v = none
  /-- Insert an absent vertex and preserve all other keys. -/
  insert_key : ∀ q v a, key q v = none → ∃ q', ops.insert q v a = some q' ∧
    ∀ w, key q' w = if w = v then some a else key q w
  /-- On a nonempty queue, extract one of its minima and remove exactly that vertex. -/
  extract_key : ∀ q, (∃ v a, key q v = some a) → ∃ a v q',
    ops.extractMin q = some ((a, v), q') ∧ key q v = some a ∧
    (∀ w b, key q w = some b → a ≤ b) ∧
    ∀ w, key q' w = if w = v then none else key q w
  /-- A strict decrease preserves all other keys and the presence of the vertex. -/
  decrease_key : ∀ q v a (b : ℕ), key q v = some a → (b : WithTop ℕ) < a →
    ∃ q', ops.decreaseKey q v b = some q' ∧
      ∀ w, key q' w = if w = v then some (b : WithTop ℕ) else key q w

private structure State (Q : Type u) (n : ℕ) where
  queue : Q
  table : Vector (WithTop ℕ × Bool) n
  counts : Counts

private def initialKey {n : ℕ} (source v : Fin n) : WithTop ℕ :=
  if v = source then 0 else ⊤

private def insertVertices {Q : Type u} {n : ℕ} (ops : QueueCalls Q n)
    (graph : DirectedAdjacency (Fin n)) (source : Fin n) : Option (State Q n) :=
  let init : State Q n := ⟨ops.empty,
    Vector.ofFn (fun v => (initialKey source v, false)), { tableQueries := n }⟩
  graph.vertices.foldlM (fun s v => do
    let q ← ops.insert s.queue v (initialKey source v)
    let counts := { s.counts with
      insertions := s.counts.insertions + 1, graphQueries := s.counts.graphQueries + 1 }
    pure { s with queue := q, counts := counts }) init

private def relax {Q : Type u} {n : ℕ} (ops : QueueCalls Q n)
    (weight : Fin n → Fin n → ℕ) (u : Fin n) (key : WithTop ℕ)
    (s : State Q n) (v : Fin n) : Option (State Q n) := do
  let s := { s with counts := { s.counts with
    scans := s.counts.scans + 1, graphQueries := s.counts.graphQueries + 1 } }
  match (key : Option ℕ) with
  | none => pure s
  | some d =>
    let (old, settled) := s.table[v]
    let alt := d + weight u v
    let s := { s with counts := { s.counts with
      tableQueries := s.counts.tableQueries + 1, graphQueries := s.counts.graphQueries + 1 } }
    if !settled && decide ((alt : WithTop ℕ) < old) then
      let q ← ops.decreaseKey s.queue v alt
      let counts := { s.counts with
        decreases := s.counts.decreases + 1, tableQueries := s.counts.tableQueries + 1 }
      pure ⟨q, s.table.set v.val ((alt : WithTop ℕ), false) v.isLt, counts⟩
    else pure s

private def rounds {Q : Type u} {n : ℕ} (ops : QueueCalls Q n)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ)
    (fuel : ℕ) (start : State Q n) : Option (State Q n) :=
  let rec loop : ℕ → State Q n → Option (State Q n)
    | 0, s => some s
    | k + 1, s => do
      let ((key, v), q) ← ops.extractMin s.queue
      let counts := { s.counts with
        extractions := s.counts.extractions + 1, tableQueries := s.counts.tableQueries + 1,
        graphQueries := s.counts.graphQueries + 1 }
      let s : State Q n := ⟨q, s.table.set v.val (key, true) v.isLt, counts⟩
      let s ← (graph.adjacency v).foldlM (relax ops weight v key) s
      loop k s
  loop fuel start

/-- Run indexed Dijkstra on a directed adjacency graph with vertex set `Fin n`, source `source`,
and nonnegative endpoint weights `weight`. Insert each vertex once, using key zero for the source
and infinity for the other vertices. Take `n` rounds: extract a minimum, mark it settled, and scan
its outgoing adjacency entries in order. A finite key `d` at `u` causes a strict decrease for an
unsettled neighbor `v` precisely if `d + weight u v` beats its table entry. Infinite keys are still
extracted and their lists scanned, but do not cause any decreases. The counts stop before the
final copy of the tentative distances into `Result.distance`. Returns `none` if a queue call
fails, rather than treating a failed call as a completed run. -/
public def runWithQueue {Q : Type u} {n : ℕ} (ops : QueueCalls Q n)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ)
    (source : Fin n) : Option (Result n) :=
  match insertVertices ops graph source with
  | none => none
  | some start =>
    match rounds ops graph weight n start with
    | none => none
    | some s => some ⟨s.table.map Prod.fst, s.counts⟩

/-- The indexed Dijkstra client instantiated with the existing binary indexed minimum queue. It
uses each operation's return value, leaving the operation's internal cost model separate. -/
public def run {n : ℕ} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → ℕ) (source : Fin n) : Option (Result n) :=
  runWithQueue {
    empty := IndexedMinQueue.empty n
    insert := fun q v key => (IndexedMinQueue.insert q v key).ret
    extractMin := fun q => (IndexedMinQueue.extractMin q).ret.map fun (entry, next) =>
      (ofLex entry, next)
    decreaseKey := fun q v key => (IndexedMinQueue.decreaseKey q v key).ret
  } graph weight source

end Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue
