/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DAGSuffixDistances
public import CSLibExt.Bioinformatics.Alignment.POAGapHeuristicAStar

/-!
# Executable suffix distances for the POA gap heuristic

The reverse-topological preprocessing of van Dijk et al., *Fast and exact gap-affine partial
order alignment with POASTA*, Bioinformatics (2024), btae757, §2.2, computes the edge extrema
used by Definitions 1–2. Connect a finite adjacency representation to the existing POA graph,
run the suffix pass, and use its entries in the existing linear-gap heuristic. The sentinel
edge has no character; at the sentinel itself only unconsumed query letters contribute.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Alignment.POASuffixDistances

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.POAGapHeuristic
open Cslib.Bioinformatics.Alignment.POAGapHeuristicAStar Relation

variable {n : ℕ} {α : Type*} {G : POAGraph (Fin n) α}

/-- An explicit outgoing adjacency representation of the given finite POA graph and a complete
certified topological order. The edge agreement is with the actual POA graph, not with a
supplied distance table. Source: van Dijk et al., btae757, §2.2, graph preprocessing. -/
structure Input (G : POAGraph (Fin n) α) where
  /-- Enumerated vertices and outgoing neighbors used by the executable pass. -/
  graph : DirectedAdjacency (Fin n)
  /-- Membership in these lists represents exactly the POA edges. -/
  edge_iff : ∀ u v, graph.Edge u v ↔ G.graph.Adj u v
  /-- Traversal order, from earlier to later POA vertices. -/
  order : List (Fin n)
  /-- The existing topological-order contract on this adjacency graph. -/
  topological : TopologicalSort.IsTopologicalOrder graph order

private theorem edge_eq (input : Input G) : input.graph.Edge = G.graph.Adj :=
  funext fun u => funext fun v => propext (input.edge_iff u v)

private theorem no_out (input : Input G) (v : Fin n) : ¬input.graph.Edge G.sink v :=
  fun h => G.sink_no_out v ((input.edge_iff _ _).mp h)

/-- Run the actual reverse-topological suffix pass to the POA end sentinel. The results count
edges, including the edge entering the sentinel. Used for Definition 1 of van Dijk et al. -/
def preprocess (input : Input G) : TimeM DAGSuffixDistances.Visits (Vector (Option (ℕ × ℕ)) n) :=
  DAGSuffixDistances.run input.graph G.sink input.order

private theorem preprocess_spec (input : Input G) (v : Fin n) :
    ((preprocess input).ret.get v).elim (∀ d, ¬RelatesInSteps G.graph.Adj v G.sink d) fun p =>
      IsLeast (pathLengths G v) p.1 ∧ IsGreatest (pathLengths G v) p.2 := by
  simpa only [preprocess, edge_eq input, pathLengths] using
    DAGSuffixDistances.run_spec input.graph G.sink input.order input.topological (no_out input) v

/-- The reverse pass produces no suffix entry precisely at vertices that cannot reach the
sentinel; at the sentinel the length-zero walk is allowed.
Source: van Dijk et al., btae757, §2.2, lengths of paths to the end node. -/
theorem preprocess_none_iff (input : Input G) (v : Fin n) :
    (preprocess input).ret.get v = none ↔ ¬ReflTransGen G.graph.Adj v G.sink := by
  have h := preprocess_spec input v
  cases he : (preprocess input).ret.get v with
  | none =>
    simp only [he, Option.elim_none] at h
    exact ⟨fun _ r => by obtain ⟨d, hd⟩ := r.relatesInSteps; exact h d hd, fun _ => rfl⟩
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [he, Option.elim_some] at h
    have loPath : RelatesInSteps G.graph.Adj v G.sink lo := h.1.1
    constructor
    · intro hn
      cases hn
    · intro hr
      exact (hr loPath.reflTransGen).elim

/-- At each vertex reaching the end sentinel, the computed pair equals the actual `dMin` and
`dMax` from `POAGapHeuristic`, with no assumption that every vertex is reachable.
Source: van Dijk et al., btae757, §2.2, preprocessing for Definition 1. -/
theorem preprocess_of_reaches (input : Input G) {v : Fin n}
    (reach : ReflTransGen G.graph.Adj v G.sink) :
    (preprocess input).ret.get v = some (dMin G v, dMax G v) := by
  have h := preprocess_spec input v
  cases he : (preprocess input).ret.get v with
  | none => exact ((preprocess_none_iff input v).mp he reach).elim
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [he, Option.elim_some] at h
    obtain ⟨hmin, hmax⟩ := exact_extrema G reach
    have hlo : lo = dMin G v := le_antisymm (h.1.2 hmin.1) (hmin.2 h.1.1)
    have hhi : hi = dMax G v := le_antisymm (hmax.2 h.2.1) (h.2.2 hmax.1)
    rw [hlo, hhi]

/-- The sentinel is itself reachable by the empty walk, so its entry is `(0, 0)`, not `none`.
Source: van Dijk et al., btae757, §2.2, edge lengths to the end node. -/
theorem preprocess_sink (input : Input G) : (preprocess input).ret.get G.sink = some (0, 0) :=
  DAGSuffixDistances.run_sink input.graph G.sink input.order input.topological (no_out input)

variable {K : Type*} [Semiring K] [PartialOrder K]

/-- Look up the executable linear-gap estimate through the preprocessed edge lengths. At a
nonterminal node subtract the final sentinel edge from each count. At the sentinel the estimate
charges only remaining query insertions. An unreachable vertex has no estimate.
Source: van Dijk et al., btae757, §2.2, Definitions 1–2. -/
def gapCostFromTable (G : POAGraph (Fin n) α) (table : Vector (Option (ℕ × ℕ)) n)
    (m : ℕ) (c : CostParams K) (s : Fin n × ℕ) : Option K :=
  (table.get s.1).map fun (lo, hi) =>
    if s.1 = G.sink then ((m - s.2 : ℕ) : K) * c.gapCost
    else gapHeuristic G c s.1 s.2 m (lo - 1) (hi - 1)

/-- On a reachable alignment state, a lookup in the computed table is the canonical remaining-gap
heuristic. This identifies the preprocessing result with the existing admissibility and
consistency results, rather than proving a different search algorithm.
Source: van Dijk et al., btae757, §2.2, Definitions 1–2 and Lemma 1. -/
theorem gapCostFromTable_eq (input : Input G) (m : ℕ) (c : CostParams K) (s : Fin n × ℕ)
    (reach : ReflTransGen G.graph.Adj s.1 G.sink) :
    gapCostFromTable G (preprocess input).ret m c s = some (remainingGapCost G m c s) := by
  rw [gapCostFromTable, preprocess_of_reaches input reach]
  by_cases h : s.1 = G.sink
  · simp [h, remainingGapCost, remainingIndels, minRemainingIndels]
  · simp [h, remainingGapCost, remainingIndels, gapHeuristic]

/-- At the sentinel, only the remaining query letters are charged as insertions.
Source: van Dijk et al., btae757, §2.2, the end-node convention for remaining characters. -/
theorem gapCostFromTable_at_sink (input : Input G) (m i : ℕ) (c : CostParams K) :
    gapCostFromTable G (preprocess input).ret m c (G.sink, i) =
      some (((m - i : ℕ) : K) * c.gapCost) := by
  rw [gapCostFromTable, preprocess_sink]
  simp

end Cslib.Bioinformatics.Alignment.POASuffixDistances
