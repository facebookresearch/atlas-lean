/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Shortest-path distance with real edge costs

In a `CostDigraph` the size parameters `n` and `m` are the cardinalities of `V` and
`{e : V × V // G.Adj e.1 e.2}`, respectively. Each adjacency proof gives a single arrow,
so a `Quiver.Path` records consecutive edges without extra choices or a simplicity constraint.
`Quiver.Reachable` asks for a path, not necessarily one of minimum cost.

## References

* [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
  (§2.9, pp. 49–50; §10.1, pp. 192–193)][mehlhorn2008toolbox].
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

/-- A directed graph on a finite vertex type `V`, without loops, with one real cost per
ordered pair of adjacent vertices. The two directions can have different costs.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§2.9, pp. 49–50; chapter 10, pp. 191–192)][mehlhorn2008toolbox]. -/
structure CostDigraph (V : Type*) [Finite V] extends Digraph V where
  loopless : ∀ v, ¬ Adj v v
  cost : {e : V × V // Adj e.1 e.2} → ℝ

namespace CostDigraph

variable {V : Type*} [Finite V] (G : CostDigraph V) {u v : V}

/-- The arrows from `u` to `v` are lifted proofs of adjacency in `G`. Thus an ordered pair
has at most one arrow, and has one precisely when it is an edge.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§2.9, p. 49)][mehlhorn2008toolbox]. -/
abbrev quiver : Quiver.{0} V := ⟨fun x y => PLift (G.Adj x y)⟩

/-- A path from `u` to `v` follows finitely many directed edges of `G`, allowing repeated
vertices and the zero-edge path from a vertex to itself.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§2.9, p. 50; §10.1, p. 192)][mehlhorn2008toolbox]. -/
abbrev Path (u v : V) := @Quiver.Path V G.quiver u v

/-- The sum of the real edge costs along `p`, counting each traversal and starting at zero
for a path with no edges.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§10.1, p. 192)][mehlhorn2008toolbox]. -/
noncomputable def pathCost (p : G.Path u v) : ℝ :=
  letI := G.quiver
  p.addWeight (fun {x y} (e : PLift (G.Adj x y)) => G.cost ⟨(x, y), e.down⟩)

/-- A path is shortest when its cost is at most the cost of every path in `G` with the
same source and target. Ties are allowed.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§10.1, pp. 192–193)][mehlhorn2008toolbox]. -/
def IsShortestPath (p : G.Path u v) : Prop :=
  IsMinOn G.pathCost Set.univ p

open scoped Classical in
/-- The distance from `u` to `v` in the finite loopless digraph `G` with real edge costs.
It is `+∞` if there is no directed path, `-∞` if paths exist but none minimizes cost,
and otherwise the cost of a minimizing path. Paths can repeat vertices; the path with no
edges has cost zero.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§2.9, pp. 49–50; §10.1, pp. 192–193, definition of μ)][mehlhorn2008toolbox]. -/
noncomputable def shortestPathDistance (u v : V) : EReal :=
  if @Quiver.Reachable V G.quiver u v then
    if h : ∃ p : G.Path u v, G.IsShortestPath p then (G.pathCost h.choose : EReal) else ⊥
  else ⊤

end CostDigraph

end Cslib.Algorithms.Lean
