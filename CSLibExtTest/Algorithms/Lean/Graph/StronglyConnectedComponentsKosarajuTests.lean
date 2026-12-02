/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents.Kosaraju
public meta import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents.Kosaraju

import Mathlib.Tactic.FinCases

/-!
# Tests for the correctness of Kosaraju's algorithm

* `#guard` checks of `kosarajuSCCs`: on a graph whose condensation runs against the vertex order,
  and on a path whose vertices are listed backwards, the components come in a topological order
  of the condensation; a vertex with a self-loop forms one component; the empty graph has none.
* On `chainGraph` (`0 ⇄ 1`, `2 → 1`, `3 → 2`) the output `[[3], [2], [0, 1]]` is computed in the
  kernel; `kosarajuSCCs_correct` then shows that `0` and `1` are strongly connected, that `0` does
  not reach `3`, and that `chainGraph` has no edge from `0` to `3`.
* In every graph, no edge enters the first block of the output from outside it.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StronglyConnectedComponentsKosarajuTests

open StronglyConnectedComponents DepthFirstSearch DepthFirstSearch.Internal
open Cslib.BuchiKosarajuEmptiness

/-! ## Executable behaviour -/

/-- `0 ⇄ 1`, `2 → 0`, `3 → 2`, `3 ⇄ 4`: the condensation is `{3, 4} → {2} → {0, 1}`, against the
vertex order. -/
def layeredGraph : DirectedAdjacency (Fin 5) where
  vertices := List.finRange 5
  vertices_nodup := List.nodup_finRange 5
  vertices_complete := List.mem_finRange
  adjacency
    | 0 => [1]
    | 1 => [0]
    | 2 => [0]
    | 3 => [2, 4]
    | _ => [3]

#guard kosarajuSCCs layeredGraph == [[3, 4], [2], [0, 1]]

/-- The path `0 → 1 → 2`, with its vertices listed as `2, 1, 0`. -/
def reversedPath : DirectedAdjacency (Fin 3) where
  vertices := [2, 1, 0]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency
    | 0 => [1]
    | 1 => [2]
    | _ => []

#guard kosarajuSCCs reversedPath == [[0], [1], [2]]

/-- One vertex with a self-loop. -/
def selfLoop : DirectedAdjacency (Fin 1) where
  vertices := List.finRange 1
  vertices_nodup := List.nodup_finRange 1
  vertices_complete := List.mem_finRange
  adjacency _ := [0]

#guard kosarajuSCCs selfLoop == [[0]]

private instance : Hashable Empty where
  hash vertex := nomatch vertex

/-- The graph with no vertex. -/
def emptyGraph : DirectedAdjacency Empty where
  vertices := []
  vertices_nodup := List.nodup_nil
  vertices_complete vertex := nomatch vertex
  adjacency vertex := nomatch vertex

#guard (kosarajuSCCs emptyGraph).isEmpty

/-! ## A computed output and its consequences -/

private theorem graph_ext {V : Type} {graph graph' : DirectedAdjacency V}
    (hvertices : graph.vertices = graph'.vertices)
    (hadjacency : graph.adjacency = graph'.adjacency) : graph = graph' := by
  cases graph
  cases graph'
  simp only at hvertices hadjacency
  subst hvertices hadjacency
  rfl

/-- `0 ⇄ 1`, `2 → 1` and `3 → 2`. -/
def chainGraph : DirectedAdjacency (Fin 4) where
  vertices := List.finRange 4
  vertices_nodup := List.nodup_finRange 4
  vertices_complete := List.mem_finRange
  adjacency
    | 0 => [1]
    | 1 => [0]
    | 2 => [1]
    | _ => [2]

/-- The transpose of `chainGraph`: `0 ⇄ 1`, `1 → 2` and `2 → 3`. -/
def chainGraphTranspose : DirectedAdjacency (Fin 4) where
  vertices := List.finRange 4
  vertices_nodup := List.nodup_finRange 4
  vertices_complete := List.mem_finRange
  adjacency
    | 0 => [1]
    | 1 => [0, 2]
    | 2 => [3]
    | _ => []

theorem transpose_chainGraph : chainGraph.transpose = chainGraphTranspose := by
  refine graph_ext rfl ?_
  funext vertex
  fin_cases vertex <;> decide

/-- The first search finishes `1`, `0`, `2`, `3` in this order. -/
theorem decreasingFinishAll_chainGraph : decreasingFinishAll chainGraph = [3, 2, 0, 1] := by
  change decreasingFinish chainGraph [0, 1, 2, 3] = [3, 2, 0, 1]
  simp [decreasingFinish, dfs, loop, initial, finish, enterFrames, chainGraph]

/-- The second search grows the trees `{3}`, `{2}` and `{0, 1}`. -/
theorem dfs_chainGraphTranspose :
    dfs chainGraphTranspose [3, 2, 0, 1] = ⟨[3, 2, 0, 1], [3, 2, 1, 0], [(1, 0)]⟩ := by
  simp [dfs, loop, initial, finish, enterFrames, chainGraphTranspose]

theorem kosarajuSCCs_chainGraph : kosarajuSCCs chainGraph = [[3], [2], [0, 1]] := by
  change splitPreorder (dfs chainGraph.transpose (decreasingFinishAll chainGraph)).forestRoots
    (dfs chainGraph.transpose (decreasingFinishAll chainGraph)).preorder = _
  rw [decreasingFinishAll_chainGraph, transpose_chainGraph, dfs_chainGraphTranspose]
  simp [splitPreorder, splitPreorder.go, Traversal.forestRoots]

/-- `0` and `1` share a block, so they are strongly connected. -/
example : StronglyConnected chainGraph 0 1 :=
  ((kosarajuSCCs_correct chainGraph).1.characterizes 0 1).mp
    ⟨[0, 1], by simp [kosarajuSCCs_chainGraph], by simp, by simp⟩

/-- `3` reaches `0`, but `0` and `3` lie in different blocks, so `0` does not reach `3`. -/
example : ¬ chainGraph.Reachable 0 3 := by
  intro reach
  have back : chainGraph.Reachable 3 0 :=
    .head (b := 2) (by simp [DirectedAdjacency.Edge, chainGraph])
      (.head (b := 1) (by simp [DirectedAdjacency.Edge, chainGraph])
        (.single (by simp [DirectedAdjacency.Edge, chainGraph])))
  obtain ⟨block, blockMem, zeroMem, threeMem⟩ :=
    ((kosarajuSCCs_correct chainGraph).1.characterizes 0 3).mpr ⟨reach, back⟩
  rw [kosarajuSCCs_chainGraph] at blockMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at blockMem
  rcases blockMem with rfl | rfl | rfl <;> simp at zeroMem threeMem

/-- `0` lies in the block at position `2` and `3` in the block at position `0`, so the
topological order of the blocks leaves no edge from `0` to `3`. -/
example : ¬ chainGraph.Edge 0 3 := by
  intro edge
  have hlen : (kosarajuSCCs chainGraph).length = 3 := by simp [kosarajuSCCs_chainGraph]
  have order := (kosarajuSCCs_correct chainGraph).2.2 2 0 (by omega) (by omega) 0
    (by simp [kosarajuSCCs_chainGraph]) 3 (by simp [kosarajuSCCs_chainGraph]) edge
  omega

/-! ## The first block -/

/-- In every graph, an edge that enters the first block of Kosaraju's output starts in it: the
first block is a source of the condensation. -/
example {V : Type} [BEq V] [Hashable V] [LawfulBEq V] [DecidableEq V]
    (graph : DirectedAdjacency V) (hfirst : 0 < (kosarajuSCCs graph).length) {u v : V}
    (hv : v ∈ (kosarajuSCCs graph)[0]) (edge : graph.Edge u v) :
    u ∈ (kosarajuSCCs graph)[0] := by
  obtain ⟨partition, -, order⟩ := kosarajuSCCs_correct graph
  obtain ⟨block, blockMem, hu⟩ :=
    List.mem_flatten.mp ((partition.covers u).mpr (graph.vertices_complete u))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp blockMem
  obtain rfl : i = 0 := Nat.le_zero.mp (order i 0 hi hfirst u hu v hv edge)
  exact hu

end Cslib.Algorithms.Lean.StronglyConnectedComponentsKosarajuTests
