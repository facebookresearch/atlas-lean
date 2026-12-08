/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
public import Mathlib.Basic.NNReal.Defs

/-! # Cuts that respect a spanning tree -/

@[expose] public section

namespace MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

open Cslib.Algorithms.Lean.Karger
open scoped NNReal

/-- The undirected edges of `G` crossing the Boolean vertex partition `X`. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : V → Bool) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ X u ≠ X v

/-- A nontrivial cut `X` k-respects `T` when `k ≥ 1` and at most `k` tree edges cross it. -/
def KRespects {V : Type*} [Fintype V] (st : State V) {G : SimpleGraph V}
    (T : G.Subgraph) (k : ℤ) (X : V → Bool) : Prop :=
  IsCut st X ∧ 1 ≤ k ∧ ((boundary T.spanningCoe X).card : ℤ) ≤ k

/-- The weight of the cut in the original graph, counting each undirected edge once. -/
noncomputable def cutWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ≥0) (X : V → Bool) : ℝ≥0 :=
  ∑ e ∈ boundary G X, w e

/-- The minimum 2-respecting cut problem asks for the least original-graph cut weight
among the cuts that 2-respect `T`. This predicate also requires that the value is attained. -/
def IsMinimumTwoRespectingCutWeight {V : Type*} [Fintype V] (st : State V)
    (G : SimpleGraph V) (T : G.Subgraph) (w : Sym2 V → ℝ≥0) (m : ℝ≥0) : Prop :=
  IsLeast {a | ∃ X : V → Bool, KRespects st T 2 X ∧ cutWeight G w X = a} m

/-- In a finite connected undirected graph, a cut is determined up to complementation by
its crossing spanning-tree edges, and every nontrivial cut crosses at least one tree edge.
Every set of one or two tree edges determines exactly one cut up to complementation.
A representative is a component after deleting those edges, incident to every deleted edge:
for one edge this is a component of its deletion; for two edges this is the middle component.
`KRespects` and `IsMinimumTwoRespectingCutWeight` give the associated respect bound and
weighted optimization problem.

Finiteness and nonnegative real edge weights in the optimization definition follow the
finite weighted-graph setting of the sources. The valid multigraph state lists all vertices
and has exactly the graph's undirected edge support; repeated or reversed entries do not
change `IsCut`. No existence of a minimum is asserted for a graph with no nontrivial cuts.

Sources: David R. Karger, "Minimum Cuts in Near-Linear Time", JACM (2000),
https://arxiv.org/abs/cs/9812007; Pawel Gawrychowski, Shay Mozes, and Oren Weimann,
"Minimum Cut in O(m log^2 n) Time", ICALP (2020), https://arxiv.org/abs/1911.01145. -/
public theorem_wanted treeCut_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconnected : G.Connected) (T : G.Subgraph)
    (hspanning : MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree T)
    (st : State V) (hvalid : st.Valid) (hverts : ∀ v : V, v ∈ st.verts)
    (hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges) :
    (∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
    (∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v))) ∧
    (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v))

end MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
