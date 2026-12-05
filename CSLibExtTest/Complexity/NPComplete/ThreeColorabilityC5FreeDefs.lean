/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC5FreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    threeColorabilityC5FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode]

/-- The edge on two vertices with `K` colours. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with three colours. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The complete graph `K₄` with three colours. -/
private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

/-- The triangle instance draws the complete graph on three vertices. -/
private theorem triangle_graph : GraphColoring.Graph triangle = ⊤ := by
  ext u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The `K₄` instance draws the complete graph on four vertices. -/
private theorem k4_graph : GraphColoring.Graph k4 = ⊤ := by
  ext u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A pattern with more vertices than the graph is not an induced subgraph of it. -/
private theorem not_indContained_of_card {k m : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin m)) (h : m < k) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- `C₅` is not an induced subgraph of a complete graph: its vertices `0` and `2` are not
adjacent. -/
private theorem c5_not_top {m : ℕ} :
    ¬ (SimpleGraph.cycleGraph 5).IsIndContained (⊤ : SimpleGraph (Fin m)) := by
  rintro ⟨f⟩
  exact absurd (f.map_rel_iff.1 ((SimpleGraph.top_adj _ _).2
    (f.injective.ne (by decide : (0 : Fin 5) ≠ 2)))) (by decide)

/-- The complete graph on four vertices is not `3`-colourable. -/
private theorem k4_not_three : ¬ GraphColoring.GraphColoringFeasible k4 := by
  intro h
  have hcf := h.cliqueFree (by decide : 3 < 4)
  rw [k4_graph] at hcf
  exact hcf Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The triangle is `3`-colourable. -/
private theorem triangle_three : GraphColoring.GraphColoringFeasible triangle :=
  (GraphColoring.Graph triangle).colorable_of_fintype

/-- The five-cycle `0 - 1 - 2 - 3 - 4 - 0` with three colours. -/
private abbrev pentagon : GraphColoringInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3)

/-- The pentagon instance draws Mathlib's cycle graph on five vertices. -/
private theorem pentagon_graph : GraphColoring.Graph pentagon = SimpleGraph.cycleGraph 5 := by
  ext u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The pentagon is `3`-colourable: colours `0, 1, 0, 1, 2` around the cycle. -/
private theorem pentagon_three : GraphColoring.GraphColoringFeasible pentagon := by
  rw [GraphColoring.GraphColoringFeasible, pentagon_graph]
  exact SimpleGraph.Coloring.colorable
    (SimpleGraph.Coloring.mk (fun v => if v = 4 then 2 else (⟨v.val % 2, by omega⟩ : Fin 3))
      fun {u v} h => by fin_cases u <;> fin_cases v <;> revert h <;> decide)

/-- The triangle is well formed and `3`-colourable; the decision problem accepts it. -/
example : threeColorabilityC5FreeDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide,
      not_indContained_of_card _ _ (by decide)⟩, rfl⟩
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw, triangle_three]

/-- `K₄` has too few vertices for an induced `C₅`, so it is well formed, but it is not
`3`-colourable; the decision problem rejects it. -/
example : WellFormed k4 ∧ threeColorabilityC5FreeDec (bitEncode k4) = false :=
  ⟨⟨⟨by unfold GraphColoring.WellFormed; decide, by decide,
      not_indContained_of_card _ _ (by decide)⟩, rfl⟩,
    by simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, k4_not_three]⟩

/-- Malformed: the pentagon is an induced `C₅`. It is `3`-colourable, so the feasibility
predicate accepts it; the decision problem rejects it. -/
example : GraphColoring.GraphColoringFeasible pentagon ∧
    threeColorabilityC5FreeDec (bitEncode pentagon) = false := by
  have hw : ¬ WellFormed pentagon := fun h => h.1.2.2 (by rw [pentagon_graph])
  exact ⟨pentagon_three, by simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound must be `3`. The edge is `2`-colourable, so the feasibility predicate
accepts it with `K = 2`; the decision problem rejects it. -/
example : GraphColoring.GraphColoringFeasible (edge 2) ∧
    threeColorabilityC5FreeDec (bitEncode (edge 2)) = false := by
  have hw : ¬ WellFormed (edge 2) := fun h => absurd h.2 (by decide)
  exact ⟨(GraphColoring.Graph (edge 2)).colorable_of_fintype.mono (by simp),
    by simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityC5FreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityC5FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free
