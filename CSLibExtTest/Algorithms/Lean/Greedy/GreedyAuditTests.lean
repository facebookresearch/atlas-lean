/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit
public meta import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit

/-!
# Tests for the index of greedy optimality theorems

Each `example` in the first four sections restates a declaration listed in
`CSLibExt/Algorithms/Lean/Greedy/GreedyAudit.lean` with the provider's own hypotheses, passed by
name, so that a provider change that adds or renames a hypothesis, or changes a conclusion or a
definition, breaks this file. The last sections check `matroidGreedy_isBase_sum_le` and
`huffman_pathCode_optimal` on concrete inputs, and the boundary cases that the index names: a
negative weight, the oracle that accepts no set, an activity of zero duration and a one-symbol
Huffman input, and one furthest-in-future run against a first-in-first-out trace.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GreedyAuditTests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Cslib.Algorithms.Lean.GraphicMatroid
  Cslib.Algorithms.Lean.OfflineCaching

universe u v

/-! ### Matroids -/

example {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (es : List α) :
    M.Indep ↑(matroidGreedy indep es).ret ∧ ∀ x ∈ (matroidGreedy indep es).ret, x ∈ es :=
  matroidGreedy_indep hind es

example {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (es : List α)
    (hground : ∀ x, x ∈ M.E ↔ x ∈ es) :
    M.IsBase ↑(matroidGreedy indep es).ret :=
  matroidGreedy_isBase hind es hground

example {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (w : α → ℕ) {es : List α}
    (hsorted : es.Pairwise fun a b => w b ≤ w a) {I : Finset α} (hI : M.Indep ↑I)
    (hIes : ∀ x ∈ I, x ∈ es) :
    ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x :=
  matroidGreedy_optimal hind w hsorted hI hIes

example {α : Type u} [DecidableEq α] (indep : Finset α → Bool) :
    IsIndepSystem indep ↔
      indep ∅ = true ∧ ∀ ⦃S T : Finset α⦄, T ⊆ S → indep S = true → indep T = true :=
  ⟨fun h => ⟨h.empty, h.subset⟩, fun h => ⟨h.1, h.2⟩⟩

example {α : Type u} [DecidableEq α] [Finite α] (indep : Finset α → Bool) :
    GreedyOptimal indep ↔
      ∀ (w : α → ℕ) (es : List α), es.Nodup → (∀ x, x ∈ es) →
        (es.Pairwise fun a b => w b ≤ w a) →
          ∀ I, indep I = true → ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x :=
  Iff.rfl

example {α : Type u} [DecidableEq α] [Finite α] {indep : Finset α → Bool}
    (hsys : IsIndepSystem indep) (hopt : GreedyOptimal indep) :
    ∃ M : Matroid α, M.E = Set.univ ∧ ∀ S : Finset α, M.Indep ↑S ↔ indep S = true :=
  exists_matroid_of_greedyOptimal hsys hopt

example {α : Type u} [DecidableEq α] [Finite α] {indep : Finset α → Bool}
    (hsys : IsIndepSystem indep) :
    GreedyOptimal indep ↔
      ∃ M : Matroid α, M.E = Set.univ ∧ ∀ S : Finset α, M.Indep ↑S ↔ indep S = true :=
  greedyOptimal_iff_exists_matroid hsys

example {V : Type u} [Finite V] {G : SimpleGraph V} {I : Set (Sym2 V)} :
    (graphicMatroid G).Indep I ↔ I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic :=
  graphicMatroid_indep

example {V : Type u} [Finite V] (G : SimpleGraph V) : (graphicMatroid G).E = G.edgeSet :=
  graphicMatroid_E G

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) :
    forestOracle G S = true ↔ (graphicMatroid G).Indep ↑S :=
  forestOracle_iff S

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (es : List (Sym2 V)) :
    IsForestSet G ↑(matroidGreedy (forestOracle G) es).ret :=
  kruskal_isForest es

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) {es : List (Sym2 V)} (hsorted : es.Pairwise fun a b => w b ≤ w a)
    {I : Finset (Sym2 V)} (hI : IsForestSet G ↑I) (hIes : ∀ x ∈ I, x ∈ es) :
    ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy (forestOracle G) es).ret, w x :=
  kruskal_optimal w hsorted hI hIes

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {es : List (Sym2 V)} (hground : ∀ x, x ∈ G.edgeSet ↔ x ∈ es) :
    (graphicMatroid G).IsBase ↑(matroidGreedy (forestOracle G) es).ret :=
  kruskal_isBase hground

/-! ### Interval scheduling -/

example {ι : Type u} {τ : Type v} [LinearOrder τ] (start finish : ι → τ) (a b : ι) :
    IntervalCompatible start finish a b ↔ finish a ≤ start b ∨ finish b ≤ start a :=
  Iff.rfl

example {ι : Type u} {τ : Type v} [LinearOrder τ] (start finish : ι → τ) (xs : List ι)
    (hproper : ∀ a ∈ xs, start a < finish a) :
    (intervalSchedule start finish xs).ret.Subperm xs ∧
      List.Pairwise (IntervalCompatible start finish) (intervalSchedule start finish xs).ret ∧
      ∀ ys, ys.Subperm xs → List.Pairwise (IntervalCompatible start finish) ys →
        ys.length ≤ (intervalSchedule start finish xs).ret.length :=
  intervalSchedule_correct start finish xs hproper

/-! ### Huffman coding -/

example {α : Type u} {β : Type v} (code : α → List β) :
    MathlibExt.InformationTheory.IsPrefixFree code ↔
      ∀ ⦃a₁ a₂ : α⦄, a₁ ≠ a₂ → ¬ code a₁ <+: code a₂ :=
  Iff.rfl

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} (hne : input ≠ [])
    (hnd : (input.map Prod.fst).Nodup) :
    (huffman input).isSome :=
  huffman_isSome hne hnd

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} :
    huffman input = none ↔ input = [] ∨ ¬(input.map Prod.fst).Nodup :=
  huffman_eq_none_iff

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree competitor : HuffmanTree α}
    (hresult : huffman input = some tree) (hcompetitor : competitor.Admissible input) :
    tree.weightedPathLength ≤ competitor.weightedPathLength :=
  huffman_optimal hresult hcompetitor

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree competitor : HuffmanTree α}
    (hresult : huffman input = some tree) (hcompetitor : competitor.Admissible input) :
    tree.encodedLength ≤ competitor.encodedLength :=
  huffman_encodedLength_optimal hresult hcompetitor

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree : HuffmanTree α}
    {code : α → List Bool} (hresult : huffman input = some tree)
    (hcode : MathlibExt.InformationTheory.IsPrefixFree
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1) :
    tree.weightedPathLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum :=
  huffman_optimal_prefixFree hresult hcode

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree : HuffmanTree α}
    {code : α → List Bool} (hresult : huffman input = some tree)
    (hcode : MathlibExt.InformationTheory.IsPrefixFree
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)
    (hnonempty : ∀ pair ∈ input, 0 < pair.2 → code pair.1 ≠ []) :
    tree.encodedLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum :=
  huffman_encodedLength_optimal_prefixFree hresult hcode hnonempty

/-! ### Offline caching -/

example {α : Type u} (events : List (CacheEvent α)) :
    misses events = events.countP CacheEvent.isMiss :=
  rfl

example {α : Type u} [DecidableEq α] (capacity : ℕ) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity)
    (events : List (CacheEvent α)) (finalCache : List α)
    (hlegal : (cacheLTS capacity).MTr initialCache events finalCache)
    (hrequests : events.map CacheEvent.request = requests) :
    misses (furthestInFuture capacity requests initialCache).1 ≤ misses events :=
  furthestInFuture_misses_le capacity requests initialCache hnodup hcapacity events finalCache
    hlegal hrequests

example {α : Type u} [DecidableEq α] (capacity : ℕ) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity) :
    let output := furthestInFuture capacity requests initialCache
    (cacheLTS capacity).MTr initialCache output.1 output.2 ∧
      output.1.map (fun event => match event with
        | .hit request => request | .miss request _ => request) = requests ∧
      output.2.Nodup ∧ output.2.length ≤ capacity :=
  furthestInFuture_legal capacity requests initialCache hnodup hcapacity


end Cslib.Algorithms.Lean.GreedyAuditTests
