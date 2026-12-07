/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The triangle on `0, 1, 2` with three colors. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- A single edge with two colors. -/
private abbrev edge : GraphColoringInstance := (2, [(0, 1)], 2)

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle is 3-colorable, but it is a triangle: for `k = 3` it is malformed. -/
example : GraphColoringFeasible triangle ∧ ¬ WellFormed 3 triangle := by
  refine ⟨(Graph triangle).colorable_of_fintype.mono (by simp), ?_⟩
  rintro ⟨-, -, h⟩
  rw [triangle_graph] at h
  exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- A single edge is triangle-free and 2-colorable: accepted for `k = 2`. -/
example : triangleFreeKColorabilityDec 2 (bitEncode edge) = true := by
  have hw : WellFormed 2 edge :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl,
      SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  have hf : GraphColoringFeasible edge := (Graph edge).colorable_of_fintype
  simp [triangleFreeKColorabilityDec, bitDecode_bitEncode, hw, hf]

/-- A single edge is not 1-colorable: rejected for `k = 1`, although it is well formed. -/
example : WellFormed 1 ((2, [(0, 1)], 1) : GraphColoringInstance) ∧
    triangleFreeKColorabilityDec 1 (bitEncode ((2, [(0, 1)], 1) : GraphColoringInstance)) =
      false := by
  have hw : WellFormed 1 ((2, [(0, 1)], 1) : GraphColoringInstance) :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl,
      SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  have hf : ¬ GraphColoringFeasible ((2, [(0, 1)], 1) : GraphColoringInstance) := by
    rintro ⟨c⟩
    have hadj : (Graph ((2, [(0, 1)], 1) : GraphColoringInstance)).Adj 0 1 := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    exact c.valid hadj (Subsingleton.elim _ _)
  exact ⟨hw, by simp [triangleFreeKColorabilityDec, bitDecode_bitEncode, hf]⟩

/-- The number of colors in the instance must be the fixed `k`. -/
example : ¬ WellFormed 3 edge := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : triangleFreeKColorabilityDec 3 [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [triangleFreeKColorabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability
