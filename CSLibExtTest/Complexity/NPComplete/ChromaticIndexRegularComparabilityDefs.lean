/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ChromaticIndexRegular (ChromaticIndexRegularInstance Graph ChromaticIndexRegularFeasible)
open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : ChromaticIndexRegularInstance) :
    chromaticIndexRegularComparabilityDec k (bitEncode i) = true ↔
      WellFormed k i ∧ ChromaticIndexRegularFeasible k i := by
  simp [chromaticIndexRegularComparabilityDec, bitDecode_bitEncode]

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
private theorem k4_wellFormed : ChromaticIndexRegular.WellFormed 3 k4 := by
  refine ⟨by decide, ?_⟩
  classical
  convert (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  · exact k4_graph
  · simp

/-- The triangle is 2-regular. -/
private theorem triangle_wellFormed : ChromaticIndexRegular.WellFormed 2 triangle := by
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

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0` is not a comparability graph. Two consecutive edges
cannot both point forward, or transitivity would join two vertices at distance two; so the
direction of the edges alternates around the cycle, which has odd length. -/
private theorem c5_not_isComparability :
    ¬ IsComparabilityGraph
      (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]) := by
  rintro ⟨r, hr, hadj⟩
  have adj : ∀ u v : Fin 5, r u v ∨ r v u ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]) := fun u v => by
    rw [← hadj]
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have e : ∀ u v : Fin 5, ((u : ℕ) + 1) % 5 = v → r u v ∨ r v u := fun u v h =>
    (adj u v).2 (by fin_cases u <;> fin_cases v <;> simp_all)
  have n : ∀ u v : Fin 5, ((u : ℕ) + 2) % 5 = v → ¬ r u v ∧ ¬ r v u := fun u v h => by
    have := (adj u v).not.2 (by fin_cases u <;> fin_cases v <;> simp_all)
    tauto
  have t : ∀ {a b c : Fin 5}, r a b → r b c → r a c := fun h₁ h₂ => hr.trans _ _ _ h₁ h₂
  have e01 := e 0 1 rfl; have e12 := e 1 2 rfl; have e23 := e 2 3 rfl
  have e34 := e 3 4 rfl; have e40 := e 4 0 rfl
  have n02 := n 0 2 rfl; have n13 := n 1 3 rfl; have n24 := n 2 4 rfl
  have n30 := n 3 0 rfl; have n41 := n 4 1 rfl
  rcases e01 with h01 | h10 <;> rcases e12 with h12 | h21 <;> rcases e23 with h23 | h32 <;>
    rcases e34 with h34 | h43 <;> rcases e40 with h40 | h04
  all_goals first
    | exact n02.1 (t h01 h12) | exact n02.2 (t h21 h10) | exact n13.1 (t h12 h23)
    | exact n13.2 (t h32 h21) | exact n24.1 (t h23 h34) | exact n24.2 (t h43 h32)
    | exact n30.1 (t h34 h40) | exact n30.2 (t h04 h43) | exact n41.1 (t h40 h01)
    | exact n41.2 (t h10 h04)

/-- A complete graph on `Fin n` is a comparability graph: compare vertices by `<`. -/
private theorem top_isComparability (n : ℕ) : IsComparabilityGraph (⊤ : SimpleGraph (Fin n)) :=
  ⟨(· < ·), inferInstance, fun u v => by rw [SimpleGraph.top_adj]; exact ne_iff_lt_or_gt⟩

/-- `K₄` is a 3-regular comparability graph with a 3-edge-coloring: the decision problem for
`k = 3` accepts it. -/
example : chromaticIndexRegularComparabilityDec 3 (bitEncode k4) = true := by
  have hw : WellFormed 3 k4 := ⟨k4_wellFormed, by rw [k4_graph]; exact top_isComparability 4⟩
  simp [chromaticIndexRegularComparabilityDec, bitDecode_bitEncode, hw, k4_feasible]

/-- The triangle is a well-formed 2-regular comparability instance whose edges need three
colors: the decision problem for `k = 2` rejects it. -/
example : chromaticIndexRegularComparabilityDec 2 (bitEncode triangle) = false := by
  have hw : WellFormed 2 triangle :=
    ⟨triangle_wellFormed, by rw [triangle_graph]; exact top_isComparability 3⟩
  simp [chromaticIndexRegularComparabilityDec, bitDecode_bitEncode, hw, triangle_infeasible]

/-- The 5-cycle is not a comparability graph, so the comparability clause rejects it. -/
example : ¬ WellFormed 2
    ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]) : ChromaticIndexRegularInstance) :=
  fun h => c5_not_isComparability h.2

/-- A comparability graph that is not 2-regular is rejected by the regularity clause of the
parent: `K₄` has degree `3`. -/
example : ¬ WellFormed 2 k4 := by
  rintro ⟨⟨-, h2⟩, -⟩
  have h3 := k4_wellFormed.2
  classical
  have := (h2.degree_eq 0).symm.trans (h3.degree_eq 0)
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : chromaticIndexRegularComparabilityDec k [true] = false := by
  have h : bitDecode (α := ChromaticIndexRegularInstance) [true] = none := rfl
  simp [chromaticIndexRegularComparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
