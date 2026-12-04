/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Edges leaving a vertex set of a preconnected graph

In a preconnected simple graph, a set of vertices that contains one vertex and misses another is
left by an edge: some edge joins a vertex of the set to a vertex outside it. The edge lies on a
walk between the two vertices (Mathlib's `SimpleGraph.Walk.exists_boundary_dart`).

## Main results

* `SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem`: in a preconnected graph, a set of
  vertices that contains some vertex `u` and misses some vertex `v` is left by an edge.
* `SimpleGraph.Preconnected.exists_rel_of_mem_of_notMem`: the same for the graph
  `SimpleGraph.fromRel r` of a relation `r`, such as the support `w_ij > 0` of a weight matrix:
  some `x` in the set and `y` outside it satisfy `r x y` or `r y x`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **An edge leaves every nonempty proper vertex set of a preconnected graph.** Let `G` be a
preconnected simple graph, so that any two vertices are joined by a walk, and let `s` be a set of
vertices of `G` with `u ∈ s` and `v ∉ s`. Then some edge of `G` joins a vertex `x ∈ s` to a
vertex `y ∉ s`.

Source: derived here, from a walk from `u` to `v` and Mathlib's
`SimpleGraph.Walk.exists_boundary_dart`. -/
theorem Preconnected.exists_adj_of_mem_of_notMem (hG : G.Preconnected) {s : Set V} {u v : V}
    (hu : u ∈ s) (hv : v ∉ s) : ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  obtain ⟨p⟩ := hG u v
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart s hu hv
  exact ⟨d.fst, hd₁, d.snd, hd₂, d.adj⟩

/-- **A related pair leaves every nonempty proper vertex set of a preconnected relation graph.**
Let `r` be a relation on `V` whose graph `SimpleGraph.fromRel r`, which joins distinct vertices `x`
and `y` whenever `r x y` or `r y x`, is preconnected, and let `s` be a set of vertices with `u ∈ s`
and `v ∉ s`. Then some `x ∈ s` and `y ∉ s` satisfy `r x y` or `r y x`. For the support of a weight
matrix `W`, with `r x y` the relation `0 < W x y`, this is an edge of positive weight leaving `s`.

Source: derived here, from `SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem`. -/
theorem Preconnected.exists_rel_of_mem_of_notMem {r : V → V → Prop}
    (hG : (fromRel r).Preconnected) {s : Set V} {u v : V} (hu : u ∈ s) (hv : v ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, r x y ∨ r y x := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hG.exists_adj_of_mem_of_notMem hu hv
  exact ⟨x, hx, y, hy, ((fromRel_adj r x y).mp hxy).2⟩

end SimpleGraph
