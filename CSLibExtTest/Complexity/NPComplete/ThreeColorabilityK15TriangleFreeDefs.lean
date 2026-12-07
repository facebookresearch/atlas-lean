/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The star `K_{1,5}`: center `0` and leaves `1, …, 5`, with three colors. -/
private abbrev star : GraphColoringInstance := (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], 3)

/-- The triangle on `0, 1, 2` with three colors. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- A single edge with three colors. -/
private abbrev edge : GraphColoringInstance := (2, [(0, 1)], 3)

private theorem star_graph : Graph star = SimpleGraph.starGraph 0 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The star is triangle-free (it is bipartite) and 3-colorable. -/
private theorem star_cliqueFree : (Graph star).CliqueFree 3 := by
  have h : (Graph star).Colorable 2 :=
    ⟨SimpleGraph.Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => by
      rw [star_graph, SimpleGraph.starGraph_adj] at h
      rcases h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]⟩
  exact h.cliqueFree (by decide)

/-- The star excludes itself: the star clause, not triangle-freeness, rejects it. -/
example : (Graph star).CliqueFree 3 ∧ ¬ WellFormed star := by
  refine ⟨star_cliqueFree, fun h => h.2.2.2 ?_⟩
  rw [star_graph]

/-- The decision problem rejects the star although it is triangle-free and 3-colorable. -/
example : threeColorabilityK15TriangleFreeDec (bitEncode star) = false := by
  have h : ¬ WellFormed star := fun h => h.2.2.2 (by rw [star_graph])
  simp [threeColorabilityK15TriangleFreeDec, bitDecode_bitEncode, h]

/-- The triangle is 3-colorable but not triangle-free. -/
example : ¬ WellFormed triangle := by
  rintro ⟨-, -, h, -⟩
  rw [triangle_graph] at h
  exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- A single edge has no triangle and no five-leaf star, and is 3-colorable. -/
example : threeColorabilityK15TriangleFreeDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, rfl,
      SimpleGraph.cliqueFree_of_card_lt (by simp), ?_⟩
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this
  have hf : GraphColoringFeasible edge :=
    ((Graph edge).colorable_of_fintype).mono (by simp)
  simp [threeColorabilityK15TriangleFreeDec, bitDecode_bitEncode, hw, hf]

/-- The number of colors must be `3`. -/
example : ¬ WellFormed ((2, [(0, 1)], 2) : GraphColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityK15TriangleFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityK15TriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree
