/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp

@[expose] public section

namespace Cslib.Algorithms.Lean.LevelNetworks

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- Residual capacity for nonnegative directed flows, combining unused forward
capacity and cancellation of reverse flow in the same direction. -/
def residualCapacity {V : Type*} (cap : V → V → ℕ) (f : V → V → ℝ)
    (u v : V) : ℝ :=
  (cap u v : ℝ) - f u v + f v u

/-- The residual graph has exactly the arcs with positive residual capacity. -/
noncomputable def residualNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (f : V → V → ℝ) : DirectedAdjacency V := by
  classical
  exact
    { vertices := (Finset.univ : Finset V).toList
      vertices_nodup := Finset.nodup_toList _
      vertices_complete := by intro v; simp
      adjacency := fun u =>
        ((Finset.univ : Finset V).filter fun v => 0 < residualCapacity cap f u v).toList }

/-- Data for a level network and its predicate on directed flows. -/
structure LevelNetwork (V : Type*) where
  distance : V → Option ℕ
  graph : DirectedAdjacency V
  capacity : V → V → ℝ
  blocking : (V → V → ℝ) → Prop

/-- **Level networks and blocking flows.** For a finite flow network with source `s`,
sink `t`, nonnegative integral capacities `cap`, and a feasible real-valued directed
flow `f`, construct its level network and the predicate of blocking flows in it.
The distance labels are the fewest residual arcs from `s`; unreachable vertices
have no label. Retain exactly the residual arcs from distance `n` to distance
`n + 1`, with their residual capacities, and assign zero capacity to other pairs.
A directed flow `g` is blocking exactly when it is feasible in the level network
and every source-to-sink path contains an arc saturated by `g`.

The finite vertex type is the standard finite-network setting. Capacities are
natural numbers; neither `f` nor `g` is required to be integral. In the directed
nonnegative-flow representation, parallel residual contributions in a direction
are combined as unused forward capacity plus cancellable reverse flow.

Sources: E. A. Dinic, "Algorithm for Solution of a Problem of Maximum Flow in
Networks with Power Estimation", Soviet Mathematics Doklady 11 (1970);
A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003). -/
def_wanted levelNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (s t : V) (f : V → V → ℝ)
    (hf : IsFeasibleFlow (fun u v => (cap u v : ℝ)) s t f) :
    { L : LevelNetwork V //
      (∀ v n, L.distance v = some n ↔
        (residualNetwork cap f).Walk n s v ∧
          ∀ k, (residualNetwork cap f).Walk k s v → n ≤ k) ∧
      (∀ u v, L.graph.Edge u v ↔
        0 < residualCapacity cap f u v ∧
          ∃ n, L.distance u = some n ∧ L.distance v = some (n + 1)) ∧
      (∀ u v, L.capacity u v =
        if v ∈ L.graph.adjacency u then residualCapacity cap f u v else 0) ∧
      (∀ g, L.blocking g ↔ IsFeasibleFlow L.capacity s t g ∧
        ∀ p, EdmondsKarp.IsPath L.graph s t p →
          ∃ e ∈ EdmondsKarp.pathEdges p, g e.1 e.2 = L.capacity e.1 e.2) }

end Cslib.Algorithms.Lean.LevelNetworks
