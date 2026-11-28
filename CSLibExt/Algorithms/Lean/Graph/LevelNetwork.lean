/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MaxFlowMinCut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Level networks and blocking flows

For natural-number capacities on `Fin n`, a level network retains the positive residual arcs
that increase the shortest residual distance from the source by exactly one. Its capacities
are real: the initial feasible flow and the blocking flow need not be integral. A blocking
flow is feasible in the level network and saturates an arc on every source-to-sink path there.

## References

* E. A. Dinic, *Algorithm for Solution of a Problem of Maximum Flow in a Network with Power
  Estimation*, Soviet Mathematics Doklady 11 (1970), 1277–1280, p. 1278 for the residual capacity
  formula. Dinic's auxiliary graph is the union of the shortest residual source-to-sink paths;
  the level graph here is unpruned and keeps every residual arc that advances one layer.
* Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  §10.6 (Dinits' algorithm).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LevelNetwork

open Cslib.Algorithms.Lean.Graph.MaxFlowMinCut (realCap)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open scoped Int

/-- **Level network.** Fix natural-number capacities $c$ on $\{0, \ldots, n-1\}$, a source $s$,
and a real arc matrix $f$ (normally a feasible flow). The residual capacity of $(u,v)$ is
$r(u,v)=c(u,v)-f(u,v)+f(v,u)$: unused forward capacity plus cancellation of reverse flow.
Let $d(v)$ be the fewest arcs from $s$ to $v$ using positive residual capacities, with no
finite distance for an unreachable vertex. The returned graph retains exactly the arcs with
$r(u,v)>0$ and finite distances satisfying $d(v)=d(u)+1$. The returned capacity is $r(u,v)$
on those arcs and zero elsewhere. There is no pruning at the sink's level.

See Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, §10.6. The construction
uses real arc flows and keeps all ascending residual arcs, whether or not they lead to the sink. -/
noncomputable def levelNetwork {n : ℕ} (capacity : Fin n → Fin n → ℕ) (source : Fin n)
    (flow : Fin n → Fin n → ℝ) : DirectedAdjacency (Fin n) × (Fin n → Fin n → ℝ) :=
  -- For an integer cap, ⌊x⌋ < cap iff x < cap (`Int.floor_lt`). This only encodes
  -- the residual support for BFS; the capacities returned below are not rounded.
  let residual := EdmondsKarp.residualGraph capacity fun u v => ⌊flow u v - flow v u⌋
  let distance := (BreadthFirstSearch.bfs residual source).distance
  let graph : DirectedAdjacency (Fin n) :=
    { residual with
      adjacency := fun u => (residual.adjacency u).filter fun v =>
        match distance u, distance v with
        | some i, some j => j == i + 1
        | _, _ => false }
  (graph, fun u v =>
    if v ∈ graph.adjacency u then realCap capacity u v - flow u v + flow v u else 0)

/-- **Blocking flow of a level network.** On $\{0, \ldots, n-1\}$ with natural-number capacities
$c$ and terminals $s,t$, $g$ is a blocking flow of the level network of $f$ if $f$ is a feasible
real $s$–$t$ flow for $c$, $g$ is a feasible real $s$–$t$ flow for the level capacities, and every
(simple) $s$–$t$ path in the level graph contains an arc $(u,v)$ on which $g(u,v)$ equals the level
capacity. Both feasibility conditions require conservation away from $s,t$ and a flow between zero
and capacity on each ordered pair. If there is no $s$–$t$ path, only the feasibility conditions
remain. If $s=t$, the singleton path has no arc, so no flow is blocking.

See Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, §10.6
(blocking phase). -/
def IsBlocking {n : ℕ} (capacity : Fin n → Fin n → ℕ) (source sink : Fin n)
    (flow blocking : Fin n → Fin n → ℝ) : Prop :=
  let level := levelNetwork capacity source flow
  IsFeasibleFlow (realCap capacity) source sink flow ∧
    IsFeasibleFlow level.2 source sink blocking ∧
    ∀ path, EdmondsKarp.IsPath level.1 source sink path →
      ∃ e ∈ EdmondsKarp.pathEdges path, blocking e.1 e.2 = level.2 e.1 e.2

end Cslib.Algorithms.Lean.LevelNetwork
