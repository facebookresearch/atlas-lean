/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TriangleFreeIndependentSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with the bound `K`. -/
private abbrev path (K : ℕ) : TriangleFreeIndependentSetInstance := (3, [(0, 1), (1, 2)], K)

/-- The triangle with the bound `K`. -/
private abbrev triangle (K : ℕ) : TriangleFreeIndependentSetInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The path has no triangle: a triangle on three vertices would use all of them, and `0` and
`2` are not adjacent. -/
private theorem path_cliqueFree : (Graph (path 0)).CliqueFree 3 := by
  intro t ht
  obtain rfl : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using ht.card_eq)
  have h := ht.isClique (by simp : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)))
    (by simp : (2 : Fin 3) ∈ (Finset.univ : Finset (Fin 3))) (by decide)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    triangleFreeIndependentSetDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [triangleFreeIndependentSetDec, bitDecode_bitEncode]

/-- The ends of the path are independent: accepted with the bound `2`. -/
example : triangleFreeIndependentSetDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := ⟨by decide, path_cliqueFree, by decide, by decide⟩
  have hf : TriangleFreeIndependentSetFeasible (path 2) := by
    refine ⟨{0, 2}, by decide, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [triangleFreeIndependentSetDec, bitDecode_bitEncode, hw, hf]

/-- No three vertices of the path are independent: with the bound `3` it is a well-formed
no-instance. -/
example : WellFormed (path 3) ∧ triangleFreeIndependentSetDec (bitEncode (path 3)) = false := by
  have hf : ¬ TriangleFreeIndependentSetFeasible (path 3) := by
    rintro ⟨s, hs, hind⟩
    have h3 : s.card = Fintype.card (Fin 3) :=
      le_antisymm (Finset.card_le_univ s) (by simpa using hs)
    obtain rfl := Finset.eq_univ_of_card s h3
    exact @hind 0 (by simp) 1 (by simp) (by decide)
      (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  exact ⟨⟨by decide, path_cliqueFree, by decide, by decide⟩,
    by simp [triangleFreeIndependentSetDec, bitDecode_bitEncode, hf]⟩

/-- The triangle has an independent vertex but contains a triangle, so it is malformed. -/
example : TriangleFreeIndependentSetFeasible (triangle 1) ∧ ¬ WellFormed (triangle 1) := by
  refine ⟨⟨{0}, by decide, by simp⟩, fun h => h.2.1 Finset.univ ⟨fun x _ y _ hxy => ?_, by simp⟩⟩
  show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj x y
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert x y
  decide

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed (path 0) ∧ ¬ WellFormed (path 4) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : triangleFreeIndependentSetDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [triangleFreeIndependentSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
