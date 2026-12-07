/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp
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

/-- Circular indexing repeats the representative as often as necessary. -/
def circularSymbol {α : Type*} (v : List α) (i : ℕ) : Option α :=
  v[(i % v.length)]?

/-- Every word occurs at exactly one position, including across the circular boundary. -/
def IsDeBruijn {α : Type*} [Fintype α] (n : ℕ) (v : List α) : Prop :=
  v.length = Fintype.card α ^ n ∧
    ∀ word : Fin n → α, ∃! start : Fin v.length,
      ∀ j : Fin n, circularSymbol v (start.val + j.val) = some (word j)

/-- Deletion of arbitrary symbols, allowing a change of circular representatives. -/
def CircularSubsequence {α : Type*} (v w : List α) : Prop :=
  ∃ r s : ℕ, (v.rotate r).Sublist (w.rotate s)

/-- Every circular window of the specified length contains the distinguished symbol. -/
def EveryWindowContains {α : Type*} (a : α) (length : ℕ) (w : List α) : Prop :=
  ∀ start : Fin w.length, ∃ j : Fin length,
    circularSymbol w (start.val + j.val) = some a

/-- The next occurrence, possibly after crossing the boundary, leaves at most `bound` symbols. -/
def GapsAtMost {α : Type*} (a : α) (bound : ℕ) (w : List α) : Prop :=
  ∀ start : Fin w.length, circularSymbol w start.val = some a →
    ∃ distance : ℕ, 0 < distance ∧ distance ≤ bound + 1 ∧
      circularSymbol w (start.val + distance) = some a ∧
      ∀ j : ℕ, 0 < j → j < distance → circularSymbol w (start.val + j) ≠ some a

abbrev Word (n k : ℕ) := Fin (n - 1) → Fin k

abbrev Block (n k : ℕ) := Fin (k ^ (n - 1))

/-- Source, word vertices, block vertices, and sink, in disjoint summands. -/
abbrev Node (n k : ℕ) := Unit ⊕ (Word n k ⊕ (Block n k ⊕ Unit))

/-- One arc per word, one per edge occurrence in a block, and one per block. -/
abbrev Arc (n k : ℕ) := Word n k ⊕ ((Block n k × Fin k) ⊕ Block n k)

/-- The head of the edge starting at `i`; the default is unused for a de Bruijn sequence. -/
def headWord (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) (i : ℕ) : Word n k :=
  fun j => (circularSymbol v (i + 1 + j.val)).getD ⟨0, hk⟩

def edgeTail {α : Type*} (n : ℕ) (edge : Fin n → α) : Fin (n - 1) → α :=
  fun j => edge ⟨j.val, by have := j.isLt; omega⟩

def edgeHead {α : Type*} (n : ℕ) (edge : Fin n → α) : Fin (n - 1) → α :=
  fun j => edge ⟨j.val + 1, by have := j.isLt; omega⟩

/-- A nonempty closed walk at `base`, using only edges containing the new symbol. -/
def ClosedDetour (n k : ℕ) (base : Fin (n - 1) → Option (Fin k))
    (edges : List (Fin n → Option (Fin k))) : Prop :=
  edges ≠ [] ∧
    edges.IsChain (fun e f => edgeHead n e = edgeTail n f) ∧
    edges.head?.map (edgeTail n) = some base ∧
    edges.getLast?.map (edgeHead n) = some base ∧
    ∀ edge ∈ edges, ∃ j : Fin n, edge j = none

/-- The circular edge sequence of `w` is obtained by inserting a closed detour after the
selected edge in each block of `v`. The detour is rooted at that block's chosen head word. -/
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

/-- The arc list retains multiplicity even when endpoints coincide. -/
noncomputable def networkArcs (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) :
    List (Fin (Fintype.card (Node n k)) × Fin (Fintype.card (Node n k))) := by
  classical
  exact (Finset.univ : Finset (Arc n k)).toList.map fun arc =>
    let ends := arcEnds n k hk v arc
    (nodeIndex n k ends.1, nodeIndex n k ends.2)

/-- Summed unit capacities, as required by the matrix representation of parallel arcs. -/
def arcCapacity {N : ℕ} (arcs : List (Fin N × Fin N)) (u v : Fin N) : ℕ :=
  (arcs.filter fun edge => edge == (u, v)).length

/-- Mathematical work for a materialized residual matrix and its transpose, followed by BFS:
one unit per matrix position, processed vertex, and inspected adjacency entry. Matrix reads,
residual tests, and queue operations are atomic; persistent-closure evaluation is excluded. -/
def searchWork {N : ℕ} (capacity : Fin N → Fin N → ℕ)
    (flow : Flow N) (sink : Fin N) : ℕ :=
  let graph := (residualGraph capacity flow).transpose
  let visited := (BreadthFirstSearch.bfs graph sink).order
  2 * ((List.finRange N).product (List.finRange N)).length + visited.length +
    (visited.map fun vertex => (graph.adjacency vertex).length).sum

/-- Dense distance-descent reconstruction inspects a row at each path vertex. Each path edge
then contributes a bottleneck comparison and two directed matrix updates. -/
def pathWork {N : ℕ} (path : List (Fin N)) : ℕ :=
  ((path.dropLast).flatMap fun _ => List.finRange N).length + 3 * (pathEdges path).length

/-- Work follows the same searches, bottlenecks, and augmentations as `EdmondsKarp.run`.
It measures the mathematical matrix algorithm, rather than execution of its flow closures. -/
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

/-- Initialize a matrix, accumulate the unit arcs, run Edmonds–Karp, and scan the arcs to
extract the assignment. Word and block labels are atomic, as in the mathematical-operation model. -/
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
        IsDeBruijn n v →
        let arcs := networkArcs n k hk v
        let capacity := arcCapacity arcs
        let source := nodeIndex n k (.inl ())
        let sink := nodeIndex n k (.inr (.inr (.inr ())))
        let flow := edmondsKarp capacity source sink
        ∃ (choice : Block n k → Word n k) (pick : Block n k → Fin k)
          (detours : Block n k → List (Fin n → Option (Fin k))) (w : List (Option (Fin k))),
          Fintype.card (Option (Fin k)) = k + 1 ∧
          IsDeBruijn n w ∧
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
