/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexPerfectDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeColoringInstance) :
    chromaticIndexPerfectDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeColoringFeasible i := by
  simp [chromaticIndexPerfectDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2` is the complete graph on three vertices. -/
private theorem triangle_graph :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A complete graph is perfect: each induced subgraph is complete, with chromatic number and
clique number both equal to its number of vertices. -/
private theorem triangle_isPerfect :
    IsPerfect (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  intro s
  classical
  have h : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).induce s = ⊤ := by
    ext a b
    rw [triangle_graph]
    simp [Subtype.ext_iff]
  rw [h, SimpleGraph.chromaticNumber_top, SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card]

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0`. -/
private abbrev c5 : SimpleGraph (Fin 5) :=
  Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

private theorem c5_adj (u v : Fin 5) :
    c5.Adj u v ↔ ((u : ℕ) + 1) % 5 = v ∨ ((v : ℕ) + 1) % 5 = u := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The 5-cycle is an odd cycle, so it has no proper 2-coloring. -/
private theorem c5_not_colorable : ¬ c5.Colorable 2 := by
  rintro ⟨c⟩
  have h : ∀ u v : Fin 5, ((u : ℕ) + 1) % 5 = v → (c u : ℕ) ≠ c v := fun u v huv h =>
    c.valid ((c5_adj u v).2 (Or.inl huv)) (Fin.ext h)
  have h01 := h 0 1 rfl; have h12 := h 1 2 rfl; have h23 := h 2 3 rfl
  have h34 := h 3 4 rfl; have h40 := h 4 0 rfl
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  have := (c 4).isLt
  omega

/-- The 5-cycle has no triangle. -/
private theorem c5_cliqueFree : c5.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  have h1 := ht.isClique (by simp : a ∈ ({a, b, c} : Finset (Fin 5))) (by simp) hab
  have h2 := ht.isClique (by simp : a ∈ ({a, b, c} : Finset (Fin 5))) (by simp) hac
  have h3 := ht.isClique (by simp : b ∈ ({a, b, c} : Finset (Fin 5))) (by simp) hbc
  rw [c5_adj] at h1 h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- The 5-cycle is not perfect: on all its vertices the clique number is at most `2`, while it
needs three colors. -/
private theorem c5_not_isPerfect : ¬ IsPerfect c5 := by
  intro h
  have heq := h Set.univ
  have hω : (c5.induce Set.univ).cliqueNum ≤ 2 := by
    refine (SimpleGraph.cliqueNum_induce_le _).trans ?_
    obtain ⟨t, ht⟩ := c5.exists_isNClique_cliqueNum
    by_contra hlt
    have hcard := ht.card_eq
    obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (s := t) (n := 3) (by omega)
    exact c5_cliqueFree u ⟨ht.isClique.subset hut, hu⟩
  have hcol : (c5.induce Set.univ).Colorable 2 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, heq]
    exact_mod_cast hω
  exact c5_not_colorable (hcol.of_hom ⟨fun v => ⟨v, Set.mem_univ v⟩, fun h => h⟩)

/-- The triangle is perfect and its three edges get three colors: it is accepted. -/
example : chromaticIndexPerfectDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : EdgeColoringInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, triangle_isPerfect, by decide⟩
  have hf : EdgeColoringFeasible (3, [(0, 1), (1, 2), (0, 2)], 3) :=
    ⟨[0, 1, 2], rfl, by decide, by decide⟩
  simp [chromaticIndexPerfectDec, bitDecode_bitEncode, hw, hf]

/-- The three edges of the triangle pairwise share an endpoint, so two colors are not enough:
the well-formed instance is rejected. -/
example : chromaticIndexPerfectDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2) : EdgeColoringInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, triangle_isPerfect, by decide⟩
  have hf : ¬ EdgeColoringFeasible (3, [(0, 1), (1, 2), (0, 2)], 2) := by
    rintro ⟨c, hlen, hlt, hconf⟩
    rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, t⟩⟩⟩⟩ <;> simp at hlen
    have hx := hlt x (by simp)
    have hy := hlt y (by simp)
    have hz := hlt z (by simp)
    dsimp only at hx hy hz
    have h01 := hconf 0 (by decide) 1 (by decide) (by decide) (by decide)
    have h02 := hconf 0 (by decide) 2 (by decide) (by decide) (by decide)
    have h12 := hconf 1 (by decide) 2 (by decide) (by decide) (by decide)
    simp at h01 h02 h12
    omega
  simp [chromaticIndexPerfectDec, bitDecode_bitEncode, hw, hf]

/-- The 5-cycle has a 3-edge-coloring, but it is not perfect: the perfect-graph clause rejects
it. -/
example : EdgeColoringFeasible (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3) ∧
    chromaticIndexPerfectDec (bitEncode
      ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3) : EdgeColoringInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3) :
      EdgeColoringInstance) := fun h => c5_not_isPerfect h.2.1
  exact ⟨⟨[0, 1, 0, 1, 2], rfl, by decide, by decide⟩,
    by simp [chromaticIndexPerfectDec, bitDecode_bitEncode, hw]⟩

/-- The empty instance with `K = 0` is feasible, but the instance must have `0 < K`. -/
example : EdgeColoringFeasible (0, [], 0) ∧ ¬ WellFormed ((0, [], 0) : EdgeColoringInstance) :=
  ⟨⟨[], rfl, by simp, by simp⟩, fun h => absurd h.2.2 (by decide)⟩

/-- A self-loop is malformed for the underlying EDGE COLORING instance. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : EdgeColoringInstance) := fun h =>
  absurd h.1 (by unfold EdgeColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticIndexPerfectDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [chromaticIndexPerfectDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect
