/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Message-passing GNNs and 1-WL color refinement (wanted statement)

A `K`-layer aggregation-based graph neural network over finite simple graphs
with initial node features in a countable set, together with the 1-dimensional
Weisfeiler–Leman color refinement (the WL test) run from the same initial
features. The single wanted declaration `messagePassingGNNWL` packages the
whole construction: GNN node features and graph embeddings alongside WL colors
and the round-by-round distinguishing verdict, pinned by the defining
equations of the page.

Source: K. Xu, W. Hu, J. Leskovec and S. Jegelka, *How Powerful are Graph
Neural Networks?*, ICLR 2019; arXiv:1810.00826, Sec. 2 (eqs. 2.1–2.4) and
Sec. 3 (the WL test). https://arxiv.org/pdf/1810.00826
-/

@[expose] public section

namespace WantedExt.ComputerScience.MessagePassingGNNWLWanted

universe u

/-- One aggregation-based message-passing layer from node features in `F` to
node features in `H`: `aggregate` folds the multiset of neighbour features
into one message, and `combine` updates the node's own feature with it. -/
structure MessagePassingLayer (F H : Type*) where
  /-- The type of aggregated neighbour messages. -/
  Message : Type*
  /-- Permutation-invariant aggregation of the neighbour-feature multiset. -/
  aggregate : Multiset F → Message
  /-- Update of a node's own feature with the aggregated message. -/
  combine : F → Message → H

/-- The multiset of features of the neighbours of `v`, keeping multiplicities. -/
def neighborFeatures {V F : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (features : V → F) (v : V) : Multiset F :=
  (G.neighborFinset v).val.map features

/-- Exact 1-WL colors over initial colors in `C`: round zero is `C` itself, and
each successor round pairs the old color with the multiset of neighbour
colors. The pairing is the page's `HASH`: one injective encoding shared by
both graphs at every round. -/
def WLColor (C : Type u) : ℕ → Type u
  | 0 => C
  | k + 1 => WLColor C k × Multiset (WLColor C k)

/-- Joint output of a `K`-layer message-passing GNN and 1-WL color refinement
run on the same two graphs from the same initial features: GNN node features
and graph embeddings, WL colors, and the distinguishing verdict at each
round. -/
structure GNNWLOutput {V W : Type*} {F : ℕ → Type*} {O : Type*} where
  /-- GNN node features on the first graph at every depth. -/
  featuresG : (k : ℕ) → V → F k
  /-- GNN node features on the second graph at every depth. -/
  featuresH : (k : ℕ) → W → F k
  /-- GNN graph embedding of the first graph. -/
  embeddingG : O
  /-- GNN graph embedding of the second graph. -/
  embeddingH : O
  /-- 1-WL colors on the first graph at every round. -/
  colorsG : (k : ℕ) → V → WLColor (F 0) k
  /-- 1-WL colors on the second graph at every round. -/
  colorsH : (k : ℕ) → W → WLColor (F 0) k
  /-- Whether 1-WL distinguishes the two graphs at each round. -/
  distinguishes : ℕ → Prop

/-- **Message-passing GNNs and 1-WL color refinement.** On finite simple graphs
`G` and `H` with initial node features `xG`, `xH` in the countable set `F 0`,
a `K`-layer aggregation-based graph neural network (`layers`, `readout`) and
the 1-dimensional Weisfeiler–Leman test run from the same initial features
produce node features with `h 0 = x` and
`h (k+1) v = COMBINE (h k v) (AGGREGATE \{\!\{ h k u : u ∈ N(v) \}\!\})`,
graph embeddings `READOUT \{\!\{ h K v \}\!\}`, WL colors with `c 0 = x` and
`c (k+1) v = HASH (c k v, \{\!\{ c k u : u ∈ N(v) \}\!\})` for one injective
encoding shared by both graphs, and distinguish the graphs at round `k`
exactly when their color multisets differ. Both graphs use the same layers,
readout, color family, and encoding, as in the source.

Source: K. Xu, W. Hu, J. Leskovec and S. Jegelka, *How Powerful are Graph
Neural Networks?*, ICLR 2019; arXiv:1810.00826, Sec. 2 (eqs. 2.1–2.4) and
Sec. 3 (the WL test). https://arxiv.org/pdf/1810.00826 -/
public def_wanted messagePassingGNNWL {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {F : ℕ → Type*} [Countable (F 0)]
    (xG : V → F 0) (xH : W → F 0) (K : ℕ)
    (layers : (k : ℕ) → MessagePassingLayer (F k) (F (k + 1)))
    {O : Type*} (readout : Multiset (F K) → O) :
    { out : GNNWLOutput (V := V) (W := W) (F := F) (O := O) //
      out.featuresG 0 = xG ∧
      out.featuresH 0 = xH ∧
      (∀ k v, out.featuresG (k + 1) v =
        (layers k).combine (out.featuresG k v)
          ((layers k).aggregate (neighborFeatures G (out.featuresG k) v))) ∧
      (∀ k w, out.featuresH (k + 1) w =
        (layers k).combine (out.featuresH k w)
          ((layers k).aggregate (neighborFeatures H (out.featuresH k) w))) ∧
      out.embeddingG = readout (Finset.univ.val.map (out.featuresG K)) ∧
      out.embeddingH = readout (Finset.univ.val.map (out.featuresH K)) ∧
      out.colorsG 0 = xG ∧
      out.colorsH 0 = xH ∧
      (∀ k v, out.colorsG (k + 1) v =
        (out.colorsG k v, neighborFeatures G (out.colorsG k) v)) ∧
      (∀ k w, out.colorsH (k + 1) w =
        (out.colorsH k w, neighborFeatures H (out.colorsH k) w)) ∧
      ∀ k, out.distinguishes k ↔
        Finset.univ.val.map (out.colorsG k) ≠
          Finset.univ.val.map (out.colorsH k) }

end WantedExt.ComputerScience.MessagePassingGNNWLWanted
