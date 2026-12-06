/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import MathlibExt.Combinatorics.SimpleGraph.MengerEdge
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.TerminalSteinerMinCutWanted

open MaxFlowMinCutWanted (IsSTCut cutCapacity)
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted (IsSTEdgeCut)

/-- A vertex-side cut separating a pair of terminals. -/
def IsSteinerCut {V : Type*} [Fintype V] [DecidableEq V]
    (R S : Finset V) : Prop :=
  ∃ s ∈ R, ∃ t ∈ R, IsSTCut s t S

/-- The unordered graph edges crossing from a vertex set to its complement. -/
def cutBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  ((Finset.univ.product Finset.univ).filter fun p : V × V =>
    G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).image fun p => s(p.1, p.2)

/-- Capacities of all cuts separating terminals in `R`. -/
def steinerCutValues {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (R : Finset V) : Set ℝ :=
  {a | ∃ S : Finset V, IsSteinerCut R S ∧ cutCapacity w S = a}

/-- The infimum of terminal-separating cut capacities; attainment is stated below. -/
noncomputable def steinerMinCutValue {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (R : Finset V) : ℝ :=
  sInf (steinerCutValues w R)

/-- A trivial vertex partition has a singleton side. -/
def IsTrivialCut {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  S.card = 1 ∨ (Finset.univ \ S).card = 1

/-- **Steiner minimum cuts of a terminal set.** In a connected finite undirected graph
with positive edge weights and at least two terminals, Steiner cuts are exactly the vertex
sets meeting but not containing all terminals. Their boundary edges separate a terminal pair,
and their capacities attain a minimum. For two terminals this is the minimum source-sink
cut value; for all vertices it is the weighted global minimum cut value. The accompanying
definition `IsTrivialCut` calls a cut trivial when either side has one vertex.

The finite vertex model is the finite `n`-vertex graph model of the cited sources. Weights
are symmetric, positive on edges, and zero on absent edges, so `cutCapacity w S` counts
each crossing undirected edge once.

Jason Li and Debmalya Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*,
FOCS (2020), arXiv:2111.02008. Matthew Ding and Jason Li, *Deterministic Minimum Steiner Cut
in Maximum Flow Time*, ESA (2024), DOI:10.4230/LIPIcs.ESA.2024.46, arXiv:2312.16415. -/
public theorem_wanted steinerMinCut_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconnected : G.Connected)
    (w : V → V → ℝ) (hsymmetric : ∀ u v, w u v = w v u)
    (hpositive : ∀ u v, G.Adj u v → 0 < w u v)
    (habsent : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (R : Finset V) (hR : 2 ≤ R.card) :
    (∀ S : Finset V, IsSteinerCut R S ↔ (S ∩ R).Nonempty ∧ ¬ R ⊆ S) ∧
    (∀ S : Finset V, IsSteinerCut R S →
      ∃ s ∈ R, ∃ t ∈ R, IsSTCut s t S ∧ IsSTEdgeCut G s t (cutBoundary G S)) ∧
    IsLeast (steinerCutValues w R) (steinerMinCutValue w R) ∧
    (∀ s t : V, s ≠ t → R = {s, t} →
      IsLeast {a : ℝ | ∃ S : Finset V, IsSTCut s t S ∧ cutCapacity w S = a}
        (steinerMinCutValue w R)) ∧
    (R = Finset.univ →
      IsLeast {a : ℝ | ∃ S : Finset V,
        S.Nonempty ∧ S ≠ Finset.univ ∧ cutCapacity w S = a} (steinerMinCutValue w R))

end MathlibExt.Combinatorics.Graph.TerminalSteinerMinCutWanted
