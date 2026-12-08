/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Topology.TDA.SimplicialPersistence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Topology.Instances.Nat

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

/-- **Graph filtration and Betti curves of a weighted complete graph.** On a finite nonempty
vertex type, positive weights on unordered pairs of distinct vertices give the complete graph
at zero and decreasing binary networks under the strict rule `w > ε`. The graph complex has
only vertices and edges; its zeroth Betti number counts connected components and its first
Betti number is the dimension of the cycle space over `ZMod 2`.

If the unordered-edge weights are distinct, the `q = p(p - 1)/2` weights, together with zero,
form `q + 1` increasing levels. Each step deletes exactly its corresponding edge. The last
network is edgeless, and every threshold network is constant on the indicated half-open
intervals or the terminal ray. The degree-zero and degree-one Betti curves are right-continuous,
constant on these same intervals, and determined by their values at the levels. For `p = 1`,
there are no positive-weight levels and every network is the single vertex.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, sections “Graph filtration” and “Betti numbers”,
Definition 1, Eq. (2), and the proof and following paragraph of Theorem 1.
https://doi.org/10.1162/netn_a_00091 -/
public theorem_wanted graph_filtration_and_betti_curves {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (w : Sym2 V → ℝ)
    (hpositive : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w e) :
    let p := Fintype.card V
    let q := p * (p - 1) / 2
    1 ≤ p ∧
    Nat.card {e : Sym2 V // ¬e.IsDiag} = q ∧
    (∀ ε : ℝ, ∀ x y : V,
      (binaryNetwork w ε).Adj x y ↔ x ≠ y ∧ ε < w s(x, y)) ∧
    binaryNetwork w 0 = ⊤ ∧
    (∀ ε ε' : ℝ, 0 ≤ ε → ε ≤ ε' → binaryNetwork w ε' ≤ binaryNetwork w ε) ∧
    (∀ G : SimpleGraph V,
      betti (graphComplex G) 0 = Nat.card G.ConnectedComponent ∧
      betti (graphComplex G) 1 = Module.finrank (ZMod 2) (cycles (graphComplex G) 1)) ∧
    (p = 1 → q = 0 ∧ ∀ ε : ℝ, 0 ≤ ε → binaryNetwork w ε = ⊥) ∧
    (Set.InjOn w {e : Sym2 V | ¬e.IsDiag} →
      ∃ order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag},
      ∃ level : Fin (q + 1) → ℝ,
        level 0 = 0 ∧ StrictMono level ∧
        (∀ k : Fin q, level k.succ = w (order k).val) ∧
        Antitone (fun k => binaryNetwork w (level k)) ∧
        (∀ k : Fin q,
          (order k).val ∈ (binaryNetwork w (level k.castSucc)).edgeSet ∧
          binaryNetwork w (level k.succ) =
            (binaryNetwork w (level k.castSucc)).deleteEdges {(order k).val}) ∧
        binaryNetwork w (level (Fin.last q)) = ⊥ ∧
        (∀ k : Fin q, ∀ ε : ℝ, level k.castSucc ≤ ε → ε < level k.succ →
          binaryNetwork w ε = binaryNetwork w (level k.castSucc)) ∧
        (∀ ε : ℝ, level (Fin.last q) ≤ ε →
          binaryNetwork w ε = binaryNetwork w (level (Fin.last q))) ∧
        (∀ ε : ℝ, 0 ≤ ε → ∃ k : Fin (q + 1),
          binaryNetwork w ε = binaryNetwork w (level k)) ∧
        (∀ d : ℕ, d ≤ 1 →
          (∀ k : Fin q, ∀ ε : ℝ, level k.castSucc ≤ ε → ε < level k.succ →
            bettiCurve w d ε = bettiCurve w d (level k.castSucc)) ∧
          (∀ ε : ℝ, level (Fin.last q) ≤ ε →
            bettiCurve w d ε = bettiCurve w d (level (Fin.last q))) ∧
          (∀ ε : ℝ, 0 ≤ ε →
            ContinuousWithinAt (bettiCurve w d) (Set.Ici ε) ε) ∧
          (∀ f : ℝ → ℕ,
            (∀ k : Fin q, ∀ ε : ℝ, level k.castSucc ≤ ε → ε < level k.succ →
              f ε = f (level k.castSucc)) →
            (∀ ε : ℝ, level (Fin.last q) ≤ ε → f ε = f (level (Fin.last q))) →
            (∀ k : Fin (q + 1), f (level k) = bettiCurve w d (level k)) →
            ∀ ε : ℝ, 0 ≤ ε → f ε = bettiCurve w d ε)))

end WantedExt.Biology.GraphFiltrationWanted
