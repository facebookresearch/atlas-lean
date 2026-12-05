/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
  (DominatingSetInstance Graph DominatingSetFeasible)

/-- `K_{3,3}`: the vertices `0, 1, 2` are each joined to `3, 4, 5`. -/
private abbrev k33 (K : ℕ) : DominatingSetInstance :=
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
private abbrev path (K : ℕ) : DominatingSetInstance := (3, [(0, 1), (1, 2)], K)

/-- `K_{3,3}` contains a subdivision of `K_{3,3}`, so it is malformed. -/
example : ¬ WellFormed (k33 2) := fun h => h.2.1 k33_subdivision

/-- The middle vertex dominates the path: accepted with the bound `1`. -/
example : dominatingSetK33FreeDec (bitEncode (path 1)) = true := by
  have hw : WellFormed (path 1) :=
    ⟨by unfold DominatingSet.WellFormed; decide, no_subdivision_of_lt (by decide) _, by decide, by decide⟩
  have hf : DominatingSetFeasible (path 1) := by
    refine ⟨{1}, by decide, fun v => ?_⟩
    fin_cases v
    · exact Or.inr ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  simp [dominatingSetK33FreeDec, bitDecode_bitEncode, hw, hf]

/-- Three isolated vertices need three dominators: with the bound `2` they are a well-formed
no-instance. -/
example : dominatingSetK33FreeDec (bitEncode ((3, [], 2) : DominatingSetInstance)) = false := by
  have hf : ¬ DominatingSetFeasible ((3, [], 2) : DominatingSetInstance) := by
    rintro ⟨S, hS, hdom⟩
    have hall : ∀ v, v ∈ S := fun v => by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
    have : (Finset.univ : Finset (Fin 3)) ⊆ S := fun v _ => hall v
    have := Finset.card_le_card this
    simp at this
    change S.card ≤ 2 at hS
    omega
  simp [dominatingSetK33FreeDec, bitDecode_bitEncode, hf]

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed (path 0) ∧ ¬ WellFormed (path 4) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetK33FreeDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetK33FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free
