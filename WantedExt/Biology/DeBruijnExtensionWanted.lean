/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp
public import MathlibExt.Combinatorics.Words.DeBruijnExtension
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-! # Extending de Bruijn sequences with evenly spread new symbols -/

@[expose] public section

namespace WantedExt.Biology.DeBruijnExtensionWanted

open Cslib.Algorithms.Lean
open EdmondsKarp

/-- The symbol of the list `v` read circularly at position `i`: `some` of the entry at position
`i` modulo the length of `v`, and `none` when `v` is empty. -/
def circularSymbol {α : Type*} (v : List α) (i : ℕ) : Option α :=
  v[(i % v.length)]?

/-- `v` is a circular subsequence of `w`: some rotation of `v` is obtained from some rotation of
`w` by deleting symbols. -/
def CircularSubsequence {α : Type*} (v w : List α) : Prop :=
  ∃ r s : ℕ, (v.rotate r).Sublist (w.rotate s)

/-- Every circular window of `w` of length `length`, one starting at each position of `w`,
contains the symbol `a`. -/
def EveryWindowContains {α : Type*} (a : α) (length : ℕ) (w : List α) : Prop :=
  ∀ start : Fin w.length, ∃ j : Fin length,
    circularSymbol w (start.val + j.val) = some a

/-- After each occurrence of `a` in `w`, read circularly, the next occurrence of `a`, possibly
after crossing the end of the list, comes after at most `bound` other symbols. -/
def GapsAtMost {α : Type*} (a : α) (bound : ℕ) (w : List α) : Prop :=
  ∀ start : Fin w.length, circularSymbol w start.val = some a →
    ∃ distance : ℕ, 0 < distance ∧ distance ≤ bound + 1 ∧
      circularSymbol w (start.val + distance) = some a ∧
      ∀ j : ℕ, 0 < j → j < distance → circularSymbol w (start.val + j) ≠ some a

abbrev Word (n k : ℕ) := Fin (n - 1) → Fin k

abbrev Block (n k : ℕ) := Fin (k ^ (n - 1))

/-- The vertices of the assignment network: a source, one vertex for each word of length
`n - 1` over `Fin k`, one for each of the `k ^ (n - 1)` blocks, and a sink, as disjoint
summands. -/
abbrev Node (n k : ℕ) := Unit ⊕ (Word n k ⊕ (Block n k ⊕ Unit))

/-- The arcs of the assignment network: one for each word of length `n - 1` (from the source),
one for each of the `k` edge positions of each of the `k ^ (n - 1)` blocks (from the head word of
that edge to the block), and one for each block (to the sink). -/
abbrev Arc (n k : ℕ) := Word n k ⊕ ((Block n k × Fin k) ⊕ Block n k)

/-- The word of length `n - 1` formed by the symbols of `v` at positions `i + 1, …, i + n - 1`,
read circularly: the head of the edge (the `n` symbols) starting at position `i`. The default
symbol `0` is used only when `v` is empty, which a de Bruijn sequence over a nonempty alphabet
is not. -/
def headWord (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) (i : ℕ) : Word n k :=
  fun j => (circularSymbol v (i + 1 + j.val)).getD ⟨0, hk⟩

def edgeTail {α : Type*} (n : ℕ) (edge : Fin n → α) : Fin (n - 1) → α :=
  fun j => edge ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩

def edgeHead {α : Type*} (n : ℕ) (edge : Fin n → α) : Fin (n - 1) → α :=
  fun j => edge ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- A nonempty closed walk at the word `base` of length `n - 1` over the enlarged alphabet: a list
of words of length `n`, each containing the new symbol `none`, in which the first starts with
`base`, the last ends with `base`, and each ends with the first `n - 1` symbols of the next. -/
def ClosedDetour (n k : ℕ) (base : Fin (n - 1) → Option (Fin k))
    (edges : List (Fin n → Option (Fin k))) : Prop :=
  edges ≠ [] ∧
    edges.IsChain (fun e f => edgeHead n e = edgeTail n f) ∧
    edges.head?.map (edgeTail n) = some base ∧
    edges.getLast?.map (edgeHead n) = some base ∧
    ∀ edge ∈ edges, ∃ j : Fin n, edge j = none

/-- Each `detours b` is a closed detour at the word `choice b`, and the circular sequence of edges
of `w` (its words of length `n`, read circularly) is, up to rotation, the sequence of edges of `v`
with `detours b` inserted right after the edge at position `b * k + pick b`, for each block `b`. -/
def SplicesAtHeads (n k : ℕ) (v : List (Fin k)) (choice : Block n k → Word n k)
    (pick : Block n k → Fin k) (detours : Block n k → List (Fin n → Option (Fin k)))
    (w : List (Option (Fin k))) : Prop :=
  (∀ block, ClosedDetour n k (fun j => some (choice block j)) (detours block)) ∧
    List.IsRotated
      ((List.range w.length).map fun i =>
        fun j : Fin n => (circularSymbol w (i + j.val)).getD none)
      ((List.range v.length).flatMap fun i =>
        [fun j : Fin n => circularSymbol v (i + j.val)] ++
          (List.ofFn fun block : Block n k =>
            if i = block.val * k + (pick block).val then detours block else []).flatten)

def arcEnds (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) :
    Arc n k → Node n k × Node n k
  | .inl word => (.inl (), .inr (.inl word))
  | .inr (.inl (block, edge)) =>
      (.inr (.inl (headWord n k hk v (block.val * k + edge.val))),
        .inr (.inr (.inl block)))
  | .inr (.inr block) => (.inr (.inr (.inl block)), .inr (.inr (.inr ())))

noncomputable def nodeIndex (n k : ℕ) : Node n k ≃ Fin (Fintype.card (Node n k)) :=
  Fintype.equivFin (Node n k)

/-- The arcs of the assignment network of `v`, as pairs of vertex numbers, one entry per arc: an
arc from the source to each word of length `n - 1`; for each block `b < k ^ (n - 1)` and each
`e < k`, an arc from the head word of the edge of `v` at position `b * k + e` to the block `b`; and
an arc from each block to the sink. Parallel arcs, which occur when two edges of a block have the
same head word, are kept as separate entries. -/
noncomputable def networkArcs (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) :
    List (Fin (Fintype.card (Node n k)) × Fin (Fintype.card (Node n k))) := by
  classical
  exact (Finset.univ : Finset (Arc n k)).toList.map fun arc =>
    let ends := arcEnds n k hk v arc
    (nodeIndex n k ends.1, nodeIndex n k ends.2)

/-- The capacity from `u` to `v` given by a list of arcs: the number of entries of the list equal
to `(u, v)`, so that each arc has capacity one and parallel arcs add up, as the matrix
representation of capacities requires. -/
def arcCapacity {N : ℕ} (arcs : List (Fin N × Fin N)) (u v : Fin N) : ℕ :=
  (arcs.filter fun edge => edge == (u, v)).length

/-- Mathematical work for a materialized residual matrix and its transpose, followed by BFS from
the sink in the transposed residual graph, as the shortest-path search of Edmonds–Karp does:
one unit per matrix position, processed vertex, and inspected adjacency entry. Matrix reads,
residual tests, and queue operations are atomic; persistent-closure evaluation is excluded. -/
def searchWork {N : ℕ} (capacity : Fin N → Fin N → ℕ)
    (flow : Flow N) (sink : Fin N) : ℕ :=
  let graph := (residualGraph capacity flow).transpose
  let visited := (BreadthFirstSearch.bfs graph sink).order
  2 * ((List.finRange N).product (List.finRange N)).length + visited.length +
    (visited.map fun vertex => (graph.adjacency vertex).length).sum

/-- The operation count of reconstructing and applying an augmenting path: `N` for the row
inspected at each vertex of the path except the last (dense distance-descent reconstruction), and
`3` for each edge of the path (a bottleneck comparison and two directed matrix updates). -/
def pathWork {N : ℕ} (path : List (Fin N)) : ℕ :=
  ((path.dropLast).flatMap fun _ => List.finRange N).length + 3 * (pathEdges path).length

/-- The operation count of `EdmondsKarp.run` with the given fuel, from the given flow: it follows
the same searches, bottlenecks and augmentations, and adds `searchWork` for every round that runs a
search and `pathWork` for every augmenting path found. It counts the matrix operations of the
mathematical algorithm, not the evaluation of the implementation's flow closures. -/
def runWork {N : ℕ} (capacity : Fin N → Fin N → ℕ) (source sink : Fin N) :
    ℕ → Flow N → ℕ
  | 0, _ => 0
  | fuel + 1, flow =>
      if source = sink then 0
      else
        let work := searchWork capacity flow sink
        match shortestPath (residualGraph capacity flow) source sink with
        | none => work
        | some path => work + pathWork path + runWork capacity source sink fuel
            (augment flow path (pathBottleneck capacity flow path))

/-- The operation count of the head selection: `N ^ 2` for initializing the capacity matrix, one
per arc for accumulating the unit arcs and one per arc for scanning them to extract the assignment,
plus `runWork` for Edmonds–Karp with fuel one more than the source capacity, from the zero flow.
Word and block labels are atomic, as in the mathematical-operation model. -/
def choiceWork {N : ℕ} (arcs : List (Fin N × Fin N)) (source sink : Fin N) : ℕ :=
  let capacity := arcCapacity arcs
  ((List.finRange N).product (List.finRange N)).length + 2 * arcs.length +
    runWork capacity source sink (sourceCapacity capacity source + 1) (zeroFlow N)

/-- Every de Bruijn sequence of positive order over a positive-sized alphabet extends to one
of the same order over exactly one additional symbol, preserving the original as a circular
subsequence. Every `n + 2*k - 1` symbols contain the new symbol; equivalently, successive new
symbols leave at most `n + 2*k - 2` other symbols between them.

The construction selects distinct head words from the `k^(n-1)` blocks of `k` Eulerian edges
using the specified unit-arc network, counting parallel occurrences separately, and inserts
closed walks of new-symbol edges at those selected heads to form the extended Eulerian cycle.
Edmonds–Karp saturates this assignment network. Selecting the heads has a uniform
`O(k^(3*n-2))` bound in the materialized-matrix mathematical-operation model of `choiceWork`;
this does not assert a runtime bound for the prerequisite's persistent-closure implementation.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
Information Processing Letters 168 (2021), 106085, https://doi.org/10.1016/j.ipl.2020.106085;
arXiv:1907.00056v2 (2020), Sections 1–2, Theorem 1 and Propositions 1–2,
https://arxiv.org/abs/1907.00056v2. -/
public theorem_wanted exists_extension_with_spread_symbols :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 0 < k) (v : List (Fin k)),
        MetaMathlibExt.DeBruijnExtension.IsDeBruijn n v →
        let arcs := networkArcs n k hk v
        let capacity := arcCapacity arcs
        let source := nodeIndex n k (.inl ())
        let sink := nodeIndex n k (.inr (.inr (.inr ())))
        let flow := edmondsKarp capacity source sink
        ∃ (choice : Block n k → Word n k) (pick : Block n k → Fin k)
          (detours : Block n k → List (Fin n → Option (Fin k))) (w : List (Option (Fin k))),
          Fintype.card (Option (Fin k)) = k + 1 ∧
          MetaMathlibExt.DeBruijnExtension.IsDeBruijn n w ∧
          CircularSubsequence (v.map some) w ∧
          EveryWindowContains none (n + 2 * k - 1) w ∧
          GapsAtMost none (n + 2 * k - 2) w ∧
          SplicesAtHeads n k v choice pick detours w ∧
          Function.Injective choice ∧
          (∀ block : Block n k,
            choice block = headWord n k hk v (block.val * k + (pick block).val) ∧
              flow (nodeIndex n k (.inr (.inl (choice block))))
                (nodeIndex n k (.inr (.inr (.inl block)))) = 1) ∧
          IsFeasible capacity source sink flow ∧
          flowValue source flow = (k ^ (n - 1) : ℕ) ∧
          Fintype.card (Node n k) = 2 * k ^ (n - 1) + 2 ∧
          arcs.length = (k + 2) * k ^ (n - 1) ∧
          choiceWork arcs source sink ≤ C * k ^ (3 * n - 2)

end WantedExt.Biology.DeBruijnExtensionWanted
