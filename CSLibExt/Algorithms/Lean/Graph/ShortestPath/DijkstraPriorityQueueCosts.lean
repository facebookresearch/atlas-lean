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

/-- The changes in the counters for a fragment consisting of settlements and adjacency scans.
Initialization is accounted for separately. -/
private structure CountStep (before after : Counts) (settlements entries : ℕ) : Prop where
  insertions : after.insertions = before.insertions
  extractions : after.extractions = before.extractions + settlements
  scans : after.scans = before.scans + entries
  decreases : after.decreases ≤ before.decreases + entries
  tableQueries : after.tableQueries ≤ before.tableQueries + settlements + 2 * entries
  graphQueries : after.graphQueries ≤ before.graphQueries + settlements + 2 * entries

private theorem CountStep.zero (c : Counts) : CountStep c c 0 0 := by
  constructor <;> simp

private theorem CountStep.trans {a b c : Counts} {i j p q : ℕ}
    (hab : CountStep a b i p) (hbc : CountStep b c j q) : CountStep a c (i + j) (p + q) := by
  obtain ⟨hi, he, hs, hd, ht, hg⟩ := hab
  obtain ⟨hi', he', hs', hd', ht', hg'⟩ := hbc
  constructor <;> omega

section

variable {Q : Type u} {n : ℕ} {ops : QueueCalls Q n}
  {key : Q → Fin n → Option (WithTop ℕ)}

/-- The pending list records exactly the unsettled vertices. Their keys agree with the table;
settled vertices are absent from the queue, even when their table key is infinite. -/
private def Matches (key : Q → Fin n → Option (WithTop ℕ))
    (pending : List (Fin n)) (s : State Q n) : Prop :=
  ∀ v, key s.queue v = (if v ∈ pending then some s.table[v].1 else none) ∧
    s.table[v].2 = decide (v ∉ pending)

private theorem insert_fold (hvalid : ops.Valid key) (source : Fin n)
    (vs : List (Fin n)) (s : State Q n) (hn : vs.Nodup)
    (habsent : ∀ v ∈ vs, key s.queue v = none) :
    ∃ t : State Q n, (vs.foldlM (fun a v => do
        let q ← ops.insert a.queue v (initialKey source v)
        let counts := { a.counts with
          insertions := a.counts.insertions + 1, graphQueries := a.counts.graphQueries + 1 }
        pure { a with queue := q, counts := counts }) s) = some t ∧
      t.table = s.table ∧
      t.counts =
        { s.counts with
          insertions := s.counts.insertions + vs.length
          graphQueries := s.counts.graphQueries + vs.length } ∧
      ∀ w, key t.queue w = if w ∈ vs then some (initialKey source w) else key s.queue w := by
  induction vs generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl, by simp⟩
  | cons v vs ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨q, hq, hkeys⟩ := hvalid.insert_key s.queue v (initialKey source v)
      (habsent v List.mem_cons_self)
    let next : State Q n := { s with queue := q, counts := { s.counts with
      insertions := s.counts.insertions + 1, graphQueries := s.counts.graphQueries + 1 } }
    have hnext (w : Fin n) (hw : w ∈ vs) : key next.queue w = none := by
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simpa [next, hkeys, hne] using habsent w (List.mem_cons_of_mem _ hw)
    obtain ⟨t, ht, htable, hcounts, hrest⟩ := ih next hn hnext
    refine ⟨t, ?_, htable, ?_, ?_⟩
    · rw [List.foldlM_cons, hq]
      exact ht
    · simpa [next, Nat.add_assoc, Nat.add_comm 1] using hcounts
    · intro w
      by_cases heq : w = v
      · subst w
        simp [hrest, hv, next, hkeys]
      · by_cases hw : w ∈ vs <;> simp [hrest, hw, heq, next, hkeys]

private theorem insertVertices_spec (hvalid : ops.Valid key)
    (graph : DirectedAdjacency (Fin n)) (source : Fin n) :
    ∃ s, insertVertices ops graph source = some s ∧ Matches key graph.vertices s ∧
      s.counts =
        { insertions := graph.vertices.length
          tableQueries := n
          graphQueries := graph.vertices.length } := by
  let init : State Q n := ⟨ops.empty,
    Vector.ofFn (fun v => (initialKey source v, false)), { tableQueries := n }⟩
  obtain ⟨s, hs, htable, hcounts, hkeys⟩ := insert_fold hvalid source graph.vertices init
    graph.vertices_nodup (fun v _ => hvalid.empty_key v)
  refine ⟨s, hs, ?_, ?_⟩
  · intro v
    simp [hkeys, htable, init, graph.vertices_complete v]
  · simpa [init] using hcounts

private theorem relax_spec (hvalid : ops.Valid key) (weight : Fin n → Fin n → ℕ)
    (u : Fin n) (distance : WithTop ℕ) (s : State Q n) (v : Fin n)
    (pending : List (Fin n)) (hs : Matches key pending s) :
    ∃ t, relax ops weight u distance s v = some t ∧ Matches key pending t ∧
      CountStep s.counts t.counts 0 1 := by
  rcases hentry : s.table[v] with ⟨old, settled⟩
  unfold relax
  simp only [hentry]
  split
  · exact ⟨_, rfl, hs, by constructor <;> dsimp <;> omega⟩
  · rename_i d
    split
    · rename_i h
      have hdecrease : settled = false ∧ ((d + weight u v : ℕ) : WithTop ℕ) < old := by
        simpa [Bool.and_eq_true] using h
      have hv : v ∈ pending := by
        by_contra hn
        have hsettled := (hs v).2
        simp [hentry, hdecrease.1, hn] at hsettled
      have hkey : key s.queue v = some old := by
        simpa [hv, hentry] using (hs v).1
      obtain ⟨q, hcall, hkeys⟩ := hvalid.decrease_key s.queue v old _ hkey hdecrease.2
      simp only [hcall, Option.pure_def]
      refine ⟨_, rfl, ?_, by constructor <;> dsimp <;> omega⟩
      intro w
      by_cases hw : w = v
      · subst w
        simp [hkeys, hv]
      · have hne : v.val ≠ w.val := fun he => hw (Fin.ext he.symm)
        simpa [hkeys, hw, Vector.getElem_set_ne _ _ hne] using hs w
    · exact ⟨_, rfl, hs, by constructor <;> dsimp <;> omega⟩

private theorem scan_spec (hvalid : ops.Valid key) (weight : Fin n → Fin n → ℕ)
    (u : Fin n) (distance : WithTop ℕ) (neighbors pending : List (Fin n))
    (s : State Q n) (hs : Matches key pending s) :
    ∃ t, neighbors.foldlM (relax ops weight u distance) s = some t ∧ Matches key pending t ∧
      CountStep s.counts t.counts 0 neighbors.length := by
  induction neighbors generalizing s with
  | nil => exact ⟨s, rfl, hs, CountStep.zero _⟩
  | cons v vs ih =>
    obtain ⟨s', hstep, hs', hc⟩ := relax_spec hvalid weight u distance s v pending hs
    obtain ⟨t, ht, hmatch, htail⟩ := ih s' hs'
    refine ⟨t, ?_, hmatch, ?_⟩
    · rw [List.foldlM_cons, hstep]
      exact ht
    · simpa [Nat.add_comm 1] using hc.trans htail

private def pendingEntries (graph : DirectedAdjacency (Fin n)) (pending : List (Fin n)) : ℕ :=
  (pending.map fun v => (graph.adjacency v).length).sum

-- Every successful extraction removes exactly one pending vertex. Its list length is charged
-- before recursing, even for an infinite key; no reachability argument is needed for the counts.
private theorem rounds_spec (hvalid : ops.Valid key) (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → ℕ) (fuel : ℕ) (s : State Q n) (pending : List (Fin n))
    (hlen : pending.length = fuel) (hn : pending.Nodup) (hs : Matches key pending s) :
    ∃ t, rounds ops graph weight fuel s = some t ∧
      CountStep s.counts t.counts fuel (pendingEntries graph pending) := by
  induction fuel generalizing pending s with
  | zero =>
    have : pending = [] := List.length_eq_zero_iff.mp hlen
    subst pending
    exact ⟨s, rfl, CountStep.zero _⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ : ∃ w, w ∈ pending := List.length_pos_iff_exists_mem.mp (by omega)
    have hwKey : key s.queue w = some s.table[w].1 := by simpa [hw] using (hs w).1
    obtain ⟨d, v, q, hcall, hvKey, _, hkeys⟩ := hvalid.extract_key s.queue ⟨w, _, hwKey⟩
    have hv : v ∈ pending := by
      by_contra h
      have := (hs v).1
      simp [h, hvKey] at this
    let next : State Q n := ⟨q, s.table.set v.val (d, true) v.isLt,
      { s.counts with
        extractions := s.counts.extractions + 1, tableQueries := s.counts.tableQueries + 1
        graphQueries := s.counts.graphQueries + 1 }⟩
    have hnext : Matches key (pending.erase v) next := by
      intro a
      by_cases ha : a = v
      · subst a
        simp [next, hkeys, hn.mem_erase_iff]
      · have hne : v.val ≠ a.val := fun he => ha (Fin.ext he.symm)
        simpa [next, hkeys, ha, hn.mem_erase_iff, Vector.getElem_set_ne _ _ hne] using hs a
    have hsettle : CountStep s.counts next.counts 1 0 := by
      constructor <;> simp [next]
    obtain ⟨s', hscan, hs', hcount⟩ := scan_spec hvalid weight v d (graph.adjacency v)
      (pending.erase v) next hnext
    have hlen' : (pending.erase v).length = k := by
      rw [List.length_erase_of_mem hv, hlen]
      rfl
    obtain ⟨t, ht, htail⟩ := ih s' (pending.erase v) hlen' (hn.erase v) hs'
    refine ⟨t, ?_, ?_⟩
    · unfold rounds at ht ⊢
      rw [rounds.loop, hcall]
      change (do
        let afterScan ← (graph.adjacency v).foldlM (relax ops weight v d) next
        rounds.loop ops graph weight k afterScan) = some t
      rw [hscan]
      exact ht
    · have hentries : pendingEntries graph pending =
          (graph.adjacency v).length + pendingEntries graph (pending.erase v) := by
        simpa only [pendingEntries, List.map_cons, List.sum_cons] using
          ((List.perm_cons_erase hv).map fun a => (graph.adjacency a).length).sum_eq
      rw [hentries]
      simpa [Nat.add_comm 1] using hsettle.trans (hcount.trans htail)

end

/-- On a directed graph on `Fin n` with nonnegative endpoint weights, an indexed queue satisfying
`QueueCalls.Valid` gives a completed Dijkstra run with `n` insertions, `n` minimum extractions,
and one scan for each of the `m` adjacency entries
(including repetitions and loops), where `m = graph.adjacencyEntryCount`. There is at most one
strict decrease per scanned entry. Initial table writes and settlements give at most `2*n`
accesses, with at most a read and a write per scanned entry, excluding the final copy of the
distances. Vertex enumeration and adjacency lookups contribute `2*n` graph queries, and scanning
entries and reading weights contribute at most `2*m` more. Thus either outside counter is at most
`2*n + 2*m`. -/
public theorem runWithQueue_operation_bounds {Q : Type*} {n : ℕ} (ops : QueueCalls Q n)
    (key : Q → Fin n → Option (WithTop ℕ)) (hvalid : ops.Valid key)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ) (source : Fin n) :
    ∃ result : Result n, runWithQueue ops graph weight source = some result ∧
      result.counts.insertions = n ∧ result.counts.extractions = n ∧
      result.counts.scans = graph.adjacencyEntryCount ∧
      result.counts.decreases ≤ graph.adjacencyEntryCount ∧
      result.counts.tableQueries ≤ 2 * n + 2 * graph.adjacencyEntryCount ∧
      result.counts.graphQueries ≤ 2 * n + 2 * graph.adjacencyEntryCount := by
  have hperm : graph.vertices.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup graph.vertices_nodup (List.nodup_finRange _)).mpr
      (fun v => by simp [graph.vertices_complete v])
  have hlen : graph.vertices.length = n := hperm.length_eq.trans List.length_finRange
  obtain ⟨s, hinit, hs, hcounts⟩ := insertVertices_spec hvalid graph source
  obtain ⟨t, hr, hc⟩ := rounds_spec hvalid graph weight n s graph.vertices hlen
    graph.vertices_nodup hs
  refine ⟨⟨t.table.map Prod.fst, t.counts⟩, ?_, ?_⟩
  · simp only [runWithQueue, hinit, hr]
  · have hentries : pendingEntries graph graph.vertices = graph.adjacencyEntryCount := rfl
    obtain ⟨hi, he, hscans, hd, ht, hg⟩ := hc
    simp only [hcounts, hlen, hentries, Nat.zero_add] at hi he hscans hd ht hg
    refine ⟨hi, he, hscans, hd, ?_, ?_⟩
    · change t.counts.tableQueries ≤ _
      omega
    · change t.counts.graphQueries ≤ _
      omega

/-- For a queue satisfying `QueueCalls.Valid`, charge nonnegative prices $c_i,c_e,c_d$ for its
operations and one for each counted table or graph access. On a graph with $n$ vertices and $m$
adjacency entries, a completed run of `runWithQueue` has charge at most
$n(c_i+c_e)+m c_d+4n+4m$, excluding the final copy of the distances into the result. This bounds
the work in the same cost model if the aggregate queue cost is at most the sum of the operation
prices for this run, as with amortized prices valid from the initialized queue. -/
public theorem runWithQueue_chargedCost_le {Q : Type*} {n : ℕ} (ops : QueueCalls Q n)
    (key : Q → Fin n → Option (WithTop ℕ)) (hvalid : ops.Valid key)
    (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ) (source : Fin n)
    (r : Result n) (h : runWithQueue ops graph weight source = some r) (ins ext dec : ℕ) :
    r.counts.chargedCost ins ext dec ≤
      n * (ins + ext) + graph.adjacencyEntryCount * dec + 4 * n +
        4 * graph.adjacencyEntryCount := by
  obtain ⟨r', hr, hi, he, _, hd, ht, hg⟩ :=
    runWithQueue_operation_bounds ops key hvalid graph weight source
  have heq := Option.some.inj (h.symm.trans hr)
  subst r'
  have hdec := Nat.mul_le_mul_right dec hd
  rw [Counts.chargedCost, hi, he, Nat.mul_add]
  omega

end Cslib.Algorithms.Lean.DirectedAdjacency.DijkstraPriorityQueue
