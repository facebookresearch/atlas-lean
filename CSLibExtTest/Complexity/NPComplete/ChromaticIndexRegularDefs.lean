/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : ChromaticIndexRegularInstance) :
    chromaticIndexRegularDec k (bitEncode i) = true ↔
      WellFormed k i ∧ ChromaticIndexRegularFeasible k i := by
  simp [chromaticIndexRegularDec, bitDecode_bitEncode]

/-- The complete graph `K₄`. -/
private abbrev k4 : ChromaticIndexRegularInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : ChromaticIndexRegularInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : ChromaticIndexRegularInstance := (3, [(0, 1), (1, 2)])

private theorem k4_graph : Graph k4 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `K₄` is 3-regular. -/
private theorem k4_wellFormed : WellFormed 3 k4 := by
  refine ⟨by decide, ?_⟩
  classical
  convert (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  · exact k4_graph
  · simp

/-- The triangle is 2-regular. -/
private theorem triangle_wellFormed : WellFormed 2 triangle := by
  refine ⟨by decide, ?_⟩
  classical
  convert (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  · exact triangle_graph
  · simp

/-- Color an edge of `K₄` by the perfect matching that contains it. -/
private def matchingColor (e : Sym2 (Fin 4)) : Fin 3 :=
  if (0 ∈ e ∧ 1 ∈ e) ∨ (2 ∈ e ∧ 3 ∈ e) then 0
  else if (0 ∈ e ∧ 2 ∈ e) ∨ (1 ∈ e ∧ 3 ∈ e) then 1 else 2

/-- `K₄` splits into three perfect matchings, so its edges have a proper 3-coloring. -/
private theorem k4_feasible : ChromaticIndexRegularFeasible 3 k4 := by
  have key : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
      (∃ v, v ∈ s(a, b) ∧ v ∈ s(c, d)) → matchingColor s(a, b) ≠ matchingColor s(c, d) := by
    unfold matchingColor; decide
  refine ⟨SimpleGraph.Coloring.mk (fun e => matchingColor e.1) ?_⟩
  rintro ⟨e, he⟩ ⟨f, hf⟩ h
  rw [SimpleGraph.lineGraph_adj_iff_exists] at h
  obtain ⟨hne, v, hve, hvf⟩ := h
  induction e using Sym2.ind with
  | _ a b =>
  induction f using Sym2.ind with
  | _ c d =>
  rw [k4_graph, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he hf
  exact key a b c d he hf (fun h => hne (Subtype.ext h)) ⟨v, hve, hvf⟩

/-- The three edges of the triangle pairwise share an endpoint, so they need three colors. -/
private theorem triangle_infeasible : ¬ ChromaticIndexRegularFeasible 2 triangle := by
  rintro ⟨c⟩
  have mem : ∀ a b : Fin 3, a ≠ b → s(a, b) ∈ (Graph triangle).edgeSet := fun a b h => by
    rw [triangle_graph, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact h
  let e₁ : (Graph triangle).edgeSet := ⟨s(0, 1), mem 0 1 (by decide)⟩
  let e₂ : (Graph triangle).edgeSet := ⟨s(1, 2), mem 1 2 (by decide)⟩
  let e₃ : (Graph triangle).edgeSet := ⟨s(0, 2), mem 0 2 (by decide)⟩
  have h₁₂ := c.valid (G := (Graph triangle).lineGraph) (v := e₁) (w := e₂)
    (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨by simp [e₁, e₂], 1, by simp [e₁], by simp [e₂]⟩)
  have h₁₃ := c.valid (G := (Graph triangle).lineGraph) (v := e₁) (w := e₃)
    (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨by simp [e₁, e₃], 0, by simp [e₁], by simp [e₃]⟩)
  have h₂₃ := c.valid (G := (Graph triangle).lineGraph) (v := e₂) (w := e₃)
    (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨by simp [e₂, e₃], 2, by simp [e₂], by simp [e₃]⟩)
  have := (c e₁).isLt; have := (c e₂).isLt; have := (c e₃).isLt
  rw [ne_eq, Fin.ext_iff] at h₁₂ h₁₃ h₂₃
  omega

/-- `K₄` is 3-regular and 3-edge-colorable: the decision problem for `k = 3` accepts it. -/
example : chromaticIndexRegularDec 3 (bitEncode k4) = true := by
  simp [chromaticIndexRegularDec, bitDecode_bitEncode, k4_wellFormed, k4_feasible]

/-- The triangle is a well-formed 2-regular instance, but its edges need three colors: the
decision problem for `k = 2` rejects it. -/
example : chromaticIndexRegularDec 2 (bitEncode triangle) = false := by
  simp [chromaticIndexRegularDec, bitDecode_bitEncode, triangle_wellFormed, triangle_infeasible]

/-- The path `0 - 1 - 2` has a 2-edge-coloring (its edges `{0, 1}` and `{1, 2}` get the colors
`0` and `1`), but vertex `0` has degree `1`, so the path is not 2-regular: the regularity clause
rejects it. -/
example :
    ChromaticIndexRegularFeasible 2 p3 ∧ chromaticIndexRegularDec 2 (bitEncode p3) = false := by
  have hadj : ∀ u v : Fin 3, (Graph p3).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have hf : ChromaticIndexRegularFeasible 2 p3 := by
    refine ⟨SimpleGraph.Coloring.mk (fun e => if (0 : Fin 3) ∈ e.1 then 0 else 1) ?_⟩
    have mem : ∀ e : Sym2 (Fin 3), e ∈ (Graph p3).edgeSet → e = s(0, 1) ∨ e = s(1, 2) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, hadj] at he
        revert he
        fin_cases a <;> fin_cases b <;> decide
    rintro ⟨e, he⟩ ⟨f, hf⟩ h
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h
    obtain ⟨hne, -⟩ := h
    rcases mem e he with rfl | rfl <;> rcases mem f hf with rfl | rfl
    · exact absurd rfl hne
    · show (if (0 : Fin 3) ∈ s(0, 1) then (0 : Fin 2) else 1) ≠
        (if (0 : Fin 3) ∈ s(1, 2) then (0 : Fin 2) else 1)
      decide
    · show (if (0 : Fin 3) ∈ s(1, 2) then (0 : Fin 2) else 1) ≠
        (if (0 : Fin 3) ∈ s(0, 1) then (0 : Fin 2) else 1)
      decide
    · exact absurd rfl hne
  have hw : ¬ WellFormed 2 p3 := by
    rintro ⟨-, hreg⟩
    classical
    have h0 := hreg.degree_eq 0
    have hsub : (Graph p3).neighborFinset 0 ⊆ {1} := fun w hw => by
      rw [SimpleGraph.mem_neighborFinset, hadj] at hw
      fin_cases w <;> simp_all
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    simp at this
    omega
  exact ⟨hf, by simp [chromaticIndexRegularDec, bitDecode_bitEncode, hw]⟩

/-- A repeated edge is malformed, whatever the degree. -/
example : ¬ WellFormed 1 ((2, [(0, 1), (0, 1)]) : ChromaticIndexRegularInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : chromaticIndexRegularDec k [true] = false := by
  have h : bitDecode (α := ChromaticIndexRegularInstance) [true] = none := rfl
  simp [chromaticIndexRegularDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
