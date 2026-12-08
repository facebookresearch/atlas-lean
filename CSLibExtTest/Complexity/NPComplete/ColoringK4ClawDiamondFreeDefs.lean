/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeDefs
import Mathlib.Combinatorics.SimpleGraph.Star

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    coloringK4ClawDiamondFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoringFeasible i := by
  simp [coloringK4ClawDiamondFreeDec, bitDecode_bitEncode]

/-- The claw `K_{1,3}` with centre `0`, and `K` colours. -/
private abbrev claw (K : ℕ) : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The diamond: `K_4` on `0, 1, 2, 3` without the edge `{0, 1}`, with `3` colours. -/
private abbrev diamondI : GraphColoringInstance :=
  (4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

/-- The complete graph `K_4` with `4` colours. -/
private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4)

/-- The triangle on `0, 1, 2` with `K` colours. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The claw instance draws Mathlib's star with centre `0`. -/
private theorem claw_graph : Graph (claw 2) = SimpleGraph.starGraph 0 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The diamond instance draws the module's `diamond`. -/
private theorem diamond_graph : Graph diamondI = diamond := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases v <;> decide

/-- The `K_4` instance draws the complete graph. -/
private theorem k4_graph : Graph k4 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle instance draws the complete graph on three vertices. -/
private theorem triangle_graph : Graph (triangle 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `K_{1,3}` embeds into the star with centre `0` as an induced subgraph. -/
private def clawEmb :
    completeBipartiteGraph (Fin 1) (Fin 3) ↪g SimpleGraph.starGraph (0 : Fin 4) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd h.symm (Fin.succ_ne_zero b)
    · exact absurd h (Fin.succ_ne_zero a)
    · exact congrArg Sum.inr (Fin.succ_injective _ h)
  map_rel_iff' := by
    intro a b
    show (SimpleGraph.starGraph (0 : Fin 4)).Adj (Sum.elim (fun _ => 0) Fin.succ a)
      (Sum.elim (fun _ => 0) Fin.succ b) ↔ _
    rcases a with a | a <;> rcases b with b | b <;>
      simp [SimpleGraph.starGraph_adj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A graph on `Fin 4` does not embed into a graph on `Fin 3`. -/
private theorem not_indContained_of_three (H : SimpleGraph (Fin 4)) (G : SimpleGraph (Fin 3)) :
    ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The bipartite claw has four vertices, so it does not embed into a graph on `Fin 3`. -/
private theorem claw_not_indContained_of_three (G : SimpleGraph (Fin 3)) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The triangle's edge list is simple. -/
private theorem triangle_gcwf : GraphColoring.WellFormed (triangle 0) := by
  unfold GraphColoring.WellFormed; decide

/-- The triangle is well formed: it has fewer than four vertices. -/
private theorem triangle_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (triangle K) :=
  ⟨triangle_gcwf, hK, SimpleGraph.cliqueFree_of_card_lt (by simp),
    claw_not_indContained_of_three _, not_indContained_of_three _ _⟩

/-- The triangle is `3`-colourable, and the decision problem accepts it. -/
example : coloringK4ClawDiamondFreeDec (bitEncode (triangle 3)) = true := by
  have hf : GraphColoringFeasible (triangle 3) :=
    (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [coloringK4ClawDiamondFreeDec, bitDecode_bitEncode, triangle_wellFormed 3 (by decide), hf]

/-- The triangle is not `2`-colourable: it has a `3`-clique. -/
private theorem triangle_not_two : ¬ GraphColoringFeasible (triangle 2) := by
  intro h
  have hcf := h.cliqueFree (by decide : 2 < 3)
  rw [show Graph (triangle 2) = ⊤ from triangle_graph] at hcf
  exact hcf Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The decision problem rejects the well-formed triangle with `2` colours. -/
example : WellFormed (triangle 2) ∧
    coloringK4ClawDiamondFreeDec (bitEncode (triangle 2)) = false :=
  ⟨triangle_wellFormed 2 (by decide),
    by simp [coloringK4ClawDiamondFreeDec, bitDecode_bitEncode, triangle_not_two]⟩

/-- The claw is `2`-colourable, but it contains an induced claw, so it is rejected. -/
example : GraphColoringFeasible (claw 2) ∧ ¬ WellFormed (claw 2) ∧
    coloringK4ClawDiamondFreeDec (bitEncode (claw 2)) = false := by
  have hc : GraphColoringFeasible (claw 2) :=
    ⟨SimpleGraph.Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => by
      rw [claw_graph, SimpleGraph.starGraph_adj] at h
      rcases h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]⟩
  have hw : ¬ WellFormed (claw 2) := fun h => h.2.2.2.1 (by rw [claw_graph]; exact ⟨clawEmb⟩)
  exact ⟨hc, hw, by simp [coloringK4ClawDiamondFreeDec, bitDecode_bitEncode, hw]⟩

/-- The diamond is an induced diamond of itself, so the diamond clause rejects it. -/
example : ¬ WellFormed diamondI := fun h => h.2.2.2.2 (by rw [diamond_graph])

/-- `K_4` is `4`-colourable but has a `4`-clique, so the `K_4` clause rejects it. -/
example : GraphColoringFeasible k4 ∧ ¬ WellFormed k4 ∧
    coloringK4ClawDiamondFreeDec (bitEncode k4) = false := by
  have hw : ¬ WellFormed k4 := by
    rintro ⟨-, -, h, -⟩
    rw [k4_graph] at h
    exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  exact ⟨(Graph k4).colorable_of_fintype.mono (by simp), hw,
    by simp [coloringK4ClawDiamondFreeDec, bitDecode_bitEncode, hw]⟩

/-- The number of colours must be positive. -/
example : ¬ WellFormed (triangle 0) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : coloringK4ClawDiamondFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [coloringK4ClawDiamondFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
