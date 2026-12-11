/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.SimplicialPersistence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Topology.Instances.Nat

/-!
# GraphFiltration: definitions

The definitions that the statements of `WantedExt.Biology.GraphFiltrationWanted`, and of the wanted
modules built on it, use, moved here unchanged so that their proofs can import them.
-/

@[expose] public section

namespace WantedExt.Biology.GraphFiltrationWanted

open MathlibExt.Topology.TDA

/-- The binary network retains precisely the unordered edges whose weights exceed the
threshold. Values of `w` on diagonal pairs are ignored. -/
def binaryNetwork {V : Type*} (w : Sym2 V → ℝ) (ε : ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ε < w e}

/-- A graph as a simplicial complex with all its vertices and edges, and no higher faces. -/
def graphComplex {V : Type*} (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s.card ≤ 2 ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1,
      fun x hx y hy hxy => hs.2.2 x (hts hx) y (hts hy) hxy⟩

/-- The Betti curve in degree `d` for weights `w` on the unordered pairs of a finite vertex type:
the function sending each real threshold `ε` to the degree-`d` simplicial Betti number over
`ZMod 2` of the graph complex (vertices and edges only) of the binary network at `ε`, whose
edges are the pairs of distinct vertices with weight greater than `ε`. -/
noncomputable def bettiCurve {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (d : ℕ) (ε : ℝ) : ℕ :=
  betti (graphComplex (binaryNetwork w ε)) d

end WantedExt.Biology.GraphFiltrationWanted
