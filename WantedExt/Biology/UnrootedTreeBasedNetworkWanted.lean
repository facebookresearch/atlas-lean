/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace WantedExt.Biology.UnrootedTreeBasedNetworkWanted

def leafSet {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | (G.neighborSet v).ncard = 1}

def IsNetwork {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v, (G.neighborSet v).ncard ≠ 2

def IsTreeBased {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafSet T = leafSet G

def IsProper {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ e ∈ G.edgeSet, G.IsBridge e →
    ∀ v, ∃ x ∈ leafSet G, (G.deleteEdges {e}).Reachable v x) ∧
  (∀ v, ¬ (G.induce ({v}ᶜ : Set V)).Preconnected →
    ∀ w : ({v}ᶜ : Set V), ∃ x : ({v}ᶜ : Set V),
      x.val ∈ leafSet G ∧ (G.induce ({v}ᶜ : Set V)).Reachable w x)

def IsBlob {V : Type*} (G : SimpleGraph V) (B : G.Subgraph) : Prop :=
  Maximal (fun C : G.Subgraph ↦
    C.Connected ∧ ∀ e ∈ C.coe.edgeSet, ¬ C.coe.IsBridge e) B

def HasLevelAtMost {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ B : G.Subgraph, IsBlob G B →
    ∃ D : Set (Sym2 B.verts), D ⊆ B.coe.edgeSet ∧ D.ncard ≤ k ∧
      (B.coe.deleteEdges D).IsTree

/-- Every finite proper unrooted phylogenetic network of level at most three is
tree-based, with no binary degree restriction. The bound is sharp: there exists
a proper network of level exactly four with eight vertices and two leaves that
is not tree-based. Leaves have degree one and are bijectively labelled by a
finite nonempty taxon set; this convention excludes an isolated singleton graph.
Properness tests deletion of both cut edges and cut vertices. Blobs are maximal
connected subgraphs without bridges, and the level bound is imposed on each
blob separately. A support tree spans every vertex and has exactly the network's
original leaves. The eight-vertex witness is represented on `Fin 8`; exact level
four means level at most four and failure of level at most three.

Source: Mareike Fischer, Michelle Galla, Lina Herbst, Yangjing Long and Kristina
Wicke, "Unrooted non-binary tree-based phylogenetic networks", Section 3.2,
Theorem 1, https://doi.org/10.48550/arXiv.1810.06853;
Discrete Applied Mathematics 294 (2021), 10–30,
https://doi.org/10.1016/j.dam.2021.01.005. -/
public theorem_wanted level_three_tree_based_bound :
    (∀ (V X : Type*) [Finite V] [Finite X] [Nonempty X] (G : SimpleGraph V)
      (_label : X ≃ leafSet G),
      IsNetwork G → IsProper G → HasLevelAtMost G 3 → IsTreeBased G) ∧
    (∃ (G : SimpleGraph (Fin 8)) (_label : Fin 2 ≃ leafSet G),
      IsNetwork G ∧ IsProper G ∧
      (leafSet G).ncard = 2 ∧ HasLevelAtMost G 4 ∧
      ¬ HasLevelAtMost G 3 ∧ ¬ IsTreeBased G)

end WantedExt.Biology.UnrootedTreeBasedNetworkWanted
