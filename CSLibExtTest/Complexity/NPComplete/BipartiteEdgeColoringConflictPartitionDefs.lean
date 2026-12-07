/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BipartiteEdgeColoringConflictPartitionInstance) :
    bipartiteEdgeColoringConflictPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ BipartiteEdgeColoringConflictPartitionFeasible i := by
  simp [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode]

/-- The two disjoint edges `{0, 1}` and `{2, 3}` form a bipartite graph: color by parity. -/
private theorem twoEdges_isBipartite :
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (2, 3)]).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} h => by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all⟩

/-- Two disjoint edges with different labels need only one color. -/
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((4, [(0, 1), (2, 3)], 1), [0, 1]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = true := by
  have hw : WellFormed ((4, [(0, 1), (2, 3)], 1), [0, 1]) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, twoEdges_isBipartite, rfl, by decide⟩
  have hf : BipartiteEdgeColoringConflictPartitionFeasible ((4, [(0, 1), (2, 3)], 1), [0, 1]) :=
    ⟨[0, 0], rfl, by decide, by dsimp only; decide⟩
  simp [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint edges with the same label conflict, so one color is not enough, although one
color suffices for the plain edge coloring: the label condition rejects this well-formed
instance. -/
example : EdgeColoringFeasible (4, [(0, 1), (2, 3)], 1) ∧
    bipartiteEdgeColoringConflictPartitionDec
      (bitEncode (((4, [(0, 1), (2, 3)], 1), [0, 0]) :
        BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  have hw : WellFormed ((4, [(0, 1), (2, 3)], 1), [0, 0]) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, twoEdges_isBipartite, rfl, by decide⟩
  have hf : ¬ BipartiteEdgeColoringConflictPartitionFeasible
      ((4, [(0, 1), (2, 3)], 1), [0, 0]) := by
    rintro ⟨c, hlen, hlt, hconf⟩
    rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
    have hx := hlt x (by simp)
    have hy := hlt y (by simp)
    dsimp only at hx hy
    exact hconf 0 (by decide) 1 (by decide) (by decide) (by decide) (by simp; omega)
  exact ⟨⟨[0, 0], rfl, by decide, by dsimp only; decide⟩,
    by simp [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode, hw, hf]⟩

/-- The triangle with three labels and three colors is feasible, but it is not bipartite: the
bipartite clause rejects it. -/
example : BipartiteEdgeColoringConflictPartitionFeasible
      ((3, [(0, 1), (1, 2), (0, 2)], 3), [0, 1, 2]) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3), [0, 1, 2]) := by
  refine ⟨⟨[0, 1, 2], rfl, by decide, by dsimp only; decide⟩, ?_⟩
  rintro ⟨-, hb, -⟩
  have htop : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
    ext u v
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  rw [htop] at hb
  exact SimpleGraph.Colorable.cliqueFree hb (by decide : 2 < 3) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- A missing label is malformed, although the missing label is read as `0` and two colors then
give a feasible coloring. -/
example : BipartiteEdgeColoringConflictPartitionFeasible ((4, [(0, 1), (2, 3)], 2), [0]) ∧
    ¬ WellFormed ((4, [(0, 1), (2, 3)], 2), [0]) :=
  ⟨⟨[0, 1], rfl, by decide, by dsimp only; decide⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- The empty instance with `K = 0` is feasible, but the instance must have `0 < K`. -/
example : BipartiteEdgeColoringConflictPartitionFeasible ((0, [], 0), []) ∧
    ¬ WellFormed ((0, [], 0), []) :=
  ⟨⟨[], rfl, by simp, by simp⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- A self-loop is malformed for the underlying EDGE COLORING instance. -/
example : ¬ WellFormed ((1, [(0, 0)], 1), [0]) := fun h =>
  absurd h.1 (by unfold EdgeColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bipartiteEdgeColoringConflictPartitionDec [true] = false := by
  have h : bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) [true] = none := rfl
  simp [bipartiteEdgeColoringConflictPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition
