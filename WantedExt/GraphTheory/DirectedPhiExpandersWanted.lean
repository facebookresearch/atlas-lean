/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.Conductance
public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp
public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents

namespace WantedExt.GraphTheory.DirectedPhiExpanders

open Cslib.Algorithms.Lean
open StronglyConnectedComponents

private noncomputable def adjacencyGraph {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Fin n) : DirectedAdjacency (Fin n) where
  vertices := List.finRange n
  vertices_nodup := List.nodup_finRange n
  vertices_complete := List.mem_finRange
  adjacency u := ((Finset.univ : Finset E).toList.filter fun e => tail e = u).map head

private def edgeCapacity {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Fin n) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => tail e = u ∧ head e = v).card

private noncomputable def boundary {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Fin n) (C S : Finset (Fin n)) : ℝ :=
  (EdmondsKarp.cutCapacity
    (fun u v => if u ∈ C ∧ v ∈ C then edgeCapacity tail head u v else 0) S : ℝ)

private noncomputable def terminalWeight {E : Type*} [DecidableEq E]
    (F : Finset E) (e : E) : ℝ :=
  if e ∈ F then 1 else 0

/-- The four predicates in the directed expansion definition family: `IsSparseCut` is a
predicate on vertex subsets marking directed `φ`-sparse cuts, `IsExpander` is the proposition
that the whole graph has no sparse cut, `IsExpanderWithTerminals` is a predicate on terminal
edge subsets `F` saying the graph expands relative to `F`, and `IsExpandingTerminalSet` is a
predicate on edge subsets `F` saying `F` itself is `φ`-expanding. This record only stores
these fields; `directedPhiExpansionDefinitions` specifies their values. -/
public structure DirectedExpansionPredicates (n : ℕ) (E : Type*) where
  IsSparseCut : Finset (Fin n) → Prop
  IsExpander : Prop
  IsExpanderWithTerminals : Finset E → Prop
  IsExpandingTerminalSet : Finset E → Prop

/-- Definitions of directed `φ`-sparse cuts, directed `φ`-expanders, expansion relative to
terminal edges, and `φ`-expanding terminal edge sets in a finite unweighted directed multigraph,
for a real parameter `0 < φ ≤ 1`.
A nonempty proper cut is sparse when the smaller directed boundary is strictly less than `φ`
times the smaller volume; an expander has no such cut. Relative expansion uses terminal volume
but counts all graph edges in each boundary. An expanding terminal set satisfies this condition
within every full mutual-reachability class, with terminal degrees still taken in the original
graph, including terminal edges crossing the component boundary.

The edge type records distinct edge identities, so parallel edges retain multiplicity. Volumes
use endpoint incidences, counting a loop twice, also for terminal volume, in accordance with
`EndpointMapMultigraph.volume`. The derived adjacency graph is used only for reachability.

Sources: Aaron Bernstein, Joakim Blikstad, Thatchaphol Saranurak and Ta-Wei Tu,
*Maximum Flow by Augmenting Paths in n^(2+o(1)) Time*, FOCS 2024, arXiv:2406.03648;
Aaron Bernstein, Maximilian Probst Gutenberg and Thatchaphol Saranurak,
*Deterministic Decremental Reachability, SCC, and Shortest Paths via Directed Expanders and
Congestion Balancing*, FOCS 2020, arXiv:2009.02584; Aurelio L. Sulser and
Maximilian Probst Gutenberg, *Near-Optimal Algorithm for Directed Expander Decompositions*,
ICALP 2025, LIPIcs 334, 132:1–132:20. -/
public def_wanted directedPhiExpansionDefinitions {n : ℕ} {E : Type*}
    [Fintype E] [DecidableEq E] (tail head : E → Fin n) (φ : ℝ)
    (hφ : 0 < φ ∧ φ ≤ 1) :
    { p : DirectedExpansionPredicates n E //
      (∀ S : Finset (Fin n), p.IsSparseCut S ↔
        S.Nonempty ∧ S ⊂ Finset.univ ∧
          min (boundary tail head Finset.univ S)
              (boundary tail head Finset.univ (Finset.univ \ S)) <
            φ * min (EndpointMapMultigraph.volume tail head (fun _ => 1) S)
              (EndpointMapMultigraph.volume tail head (fun _ => 1) (Finset.univ \ S))) ∧
      (p.IsExpander ↔ ∀ S : Finset (Fin n), ¬ p.IsSparseCut S) ∧
      (∀ F : Finset E, p.IsExpanderWithTerminals F ↔
        ∀ S : Finset (Fin n), S.Nonempty → S ⊂ Finset.univ →
          ¬ min (boundary tail head Finset.univ S)
                (boundary tail head Finset.univ (Finset.univ \ S)) <
              φ * min (EndpointMapMultigraph.volume tail head (terminalWeight F) S)
                (EndpointMapMultigraph.volume tail head (terminalWeight F) (Finset.univ \ S))) ∧
      (∀ F : Finset E, p.IsExpandingTerminalSet F ↔
        ∀ C : Finset (Fin n),
          (∃ pivot : Fin n, ∀ v : Fin n,
            v ∈ C ↔ StronglyConnected (adjacencyGraph tail head) pivot v) →
          ∀ S : Finset (Fin n), S.Nonempty → S ⊂ C →
            ¬ min (boundary tail head C S) (boundary tail head C (C \ S)) <
                φ * min (EndpointMapMultigraph.volume tail head (terminalWeight F) S)
                  (EndpointMapMultigraph.volume tail head (terminalWeight F) (C \ S))) }

end WantedExt.GraphTheory.DirectedPhiExpanders
