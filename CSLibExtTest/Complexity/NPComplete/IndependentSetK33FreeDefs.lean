/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33FreeDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- `K_{3,3}`: the vertices `0, 1, 2` are each joined to `3, 4, 5`. -/
private abbrev k33 (K : ℕ) : TriangleFreeIndependentSetInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], K)

private theorem k33_adj (i j : Fin 3) :
    (Graph (k33 0)).Adj (![0, 1, 2] i) (![3, 4, 5] j) := by
  show (Cslib.Complexity.Karp.edgeGraph 6
    [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]).Adj _ _
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- `K_{3,3}` is a subdivision of itself: the branch vertices are its vertices and the nine
paths are its edges. -/
private theorem k33_subdivision :
    DominatingSetK33Free.HasK33Subdivision (Graph (k33 0)) := by
  refine ⟨![0, 1, 2], ![3, 4, 5], fun i j => .cons (k33_adj i j) .nil, ?_, ?_, ?_⟩
  · intro x y h
    revert x y
    decide
  · intro i j
    simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_nil, SimpleGraph.Walk.nil_nil,
      SimpleGraph.Walk.support_nil, List.mem_singleton, true_and]
    exact (k33_adj i j).ne
  · intro i j k l _ v hv _
    simpa using hv

/-- A graph on fewer than six vertices has no six distinct branch vertices. -/
private theorem no_subdivision_of_lt {n : ℕ} (hn : n < 6) (G : SimpleGraph (Fin n)) :
    ¬ DominatingSetK33Free.HasK33Subdivision G := by
  rintro ⟨a, b, -, h, -⟩
  have := Fintype.card_le_of_injective _ h
  simp at this
  omega

/-- The path `0 - 1 - 2` with the bound `K`. -/
private abbrev path (K : ℕ) : TriangleFreeIndependentSetInstance := (3, [(0, 1), (1, 2)], K)

/-- The `K_{3,3}` subdivisions excluded here are those of `DominatingSetK33Free`. -/
example (G : SimpleGraph (Fin 6)) :
    HasK33Subdivision G ↔ DominatingSetK33Free.HasK33Subdivision G := Iff.rfl

/-- `K_{3,3}` contains a subdivision of `K_{3,3}`, so it is malformed. -/
example : ¬ WellFormed (k33 2) := fun h => h.2.1 k33_subdivision

/-- The two ends of the path are independent: accepted with the bound `2`. -/
example : independentSetK33FreeDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) :=
    ⟨by decide, no_subdivision_of_lt (by decide) _, by decide, by decide⟩
  have hf : TriangleFreeIndependentSetFeasible (path 2) := by
    refine ⟨{0, 2}, by decide, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [independentSetK33FreeDec, bitDecode_bitEncode, hw, hf]

/-- No three vertices of the path are independent: with the bound `3` it is a well-formed
no-instance. -/
example : independentSetK33FreeDec (bitEncode (path 3)) = false := by
  have hf : ¬ TriangleFreeIndependentSetFeasible (path 3) := by
    rintro ⟨s, hs, hind⟩
    have h3 : s.card = Fintype.card (Fin 3) := le_antisymm (Finset.card_le_univ s) (by simpa using hs)
    obtain rfl := Finset.eq_univ_of_card s h3
    exact @hind 0 (by simp) 1 (by simp) (by decide)
      (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  simp [independentSetK33FreeDec, bitDecode_bitEncode, hf]

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed (path 0) ∧ ¬ WellFormed (path 4) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetK33FreeDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetK33FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
