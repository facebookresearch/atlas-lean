/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathwidthChordalGraphsInstance) :
    pathwidthCocomparabilityGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode]

/-- One bag holding every vertex is a path decomposition, so a bound `K` with `n ≤ K + 1` is
feasible. -/
private theorem feasible_of_le (i : PathwidthChordalGraphsInstance) (h : i.1 ≤ i.2.2 + 1) :
    PathwidthChordalGraphsFeasible i :=
  ⟨1, fun _ => Finset.univ, ⟨fun _ => ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ => Finset.mem_univ _⟩, fun _ => by simpa using h⟩

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev tri (K : ℕ) : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle's edge list spans the complete graph. -/
private theorem triEdges_top :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- With bags of at most two vertices, the triangle has no path decomposition: each edge needs
a bag of its own, and the middle one of the three bags misses the vertex the other two share. -/
private theorem tri_not_feasible : ¬ PathwidthChordalGraphsFeasible (tri 1) := by
  rintro ⟨r, X, ⟨-, hE, hC⟩, hcard⟩
  have hE' : ∀ u v : Fin 3, u ≠ v → ∃ t, u ∈ X t ∧ v ∈ X t := fun u v h =>
    hE u v (by rw [show Graph (tri 1) = ⊤ from triEdges_top]; exact h)
  have big : ∀ t, (0 : Fin 3) ∈ X t → (1 : Fin 3) ∈ X t → (2 : Fin 3) ∈ X t → False := by
    intro t h0 h1 h2
    have hs : (Finset.univ : Finset (Fin 3)) ⊆ X t := by
      intro x _
      fin_cases x <;> assumption
    have := (Finset.card_le_card hs).trans (hcard t)
    simp at this
  obtain ⟨a, ha0, ha1⟩ := hE' 0 1 (by decide)
  obtain ⟨b, hb0, hb2⟩ := hE' 0 2 (by decide)
  obtain ⟨c, hc1, hc2⟩ := hE' 1 2 (by decide)
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | exact big b hb0 (hC 1 a b c h1 h2 ha1 hc1) hb2
    | exact big b hb0 (hC 1 c b a h2 h1 hc1 ha1) hb2
    | exact big a ha0 ha1 (hC 2 b a c h1 h3 hb2 hc2)
    | exact big a ha0 ha1 (hC 2 c a b h3 h1 hc2 hb2)
    | exact big c (hC 0 a c b h3 h2 ha0 hb0) hc1 hc2
    | exact big c (hC 0 b c a h2 h3 hb0 ha0) hc1 hc2

open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- The empty relation orients the complement of the triangle, which has no edges. -/
private theorem triEdges_compl :
    IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)])ᶜ := by
  rw [triEdges_top]
  exact ⟨fun _ _ => False, { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
    fun u v => by simp⟩

/-- The triangle is a cocomparability graph with pathwidth `2`: accepted with `K = 2`. -/
example : pathwidthCocomparabilityGraphsDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) := ⟨by decide, triEdges_compl, by decide⟩
  have hf : PathwidthChordalGraphsFeasible (tri 2) := feasible_of_le _ le_rfl
  simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The triangle is a well-formed cocomparability instance, but its pathwidth exceeds `1`:
rejected with `K = 1`. -/
example : WellFormed (tri 1) ∧ pathwidthCocomparabilityGraphsDec (bitEncode (tri 1)) = false :=
  ⟨⟨by decide, triEdges_compl, by decide⟩,
    by simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`, which is not chordal, with bound `3`. -/
private abbrev c4 : PathwidthChordalGraphsInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3)

/-- The complement of the 4-cycle is the matching `{0, 2}`, `{1, 3}`; orienting each edge
gives a strict order with no chains. -/
private theorem c4_compl :
    IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)])ᶜ := by
  refine ⟨fun u v : Fin 4 => ((u : ℕ), (v : ℕ)) = (0, 2) ∨ ((u : ℕ), (v : ℕ)) = (1, 3),
    { irrefl := by decide, trans := by decide }, fun u v => ?_⟩
  simp only [SimpleGraph.compl_adj, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The 4-cycle is a cocomparability graph but not chordal, so this module accepts it where the
chordal parent's class would not. -/
example : pathwidthCocomparabilityGraphsDec (bitEncode c4) = true := by
  have hw : WellFormed c4 := ⟨by decide, c4_compl, by decide⟩
  simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode, hw, feasible_of_le c4 le_rfl]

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

/-- The pentagram `0 - 2 - 4 - 1 - 3 - 0` with bound `4`. -/
private abbrev pentagram : PathwidthChordalGraphsInstance :=
  (5, [(0, 2), (2, 4), (1, 4), (1, 3), (0, 3)], 4)

/-- The complement of the pentagram is the 5-cycle. -/
private theorem pentagram_compl :
    (Cslib.Complexity.Karp.edgeGraph 5 [(0, 2), (2, 4), (1, 4), (1, 3), (0, 3)])ᶜ =
      Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] := by
  ext u v
  simp only [SimpleGraph.compl_adj, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The pentagram's complement is the 5-cycle, which is not a comparability graph: malformed,
although one bag of five vertices covers it with `K = 4`. -/
example : PathwidthChordalGraphsFeasible pentagram ∧
    pathwidthCocomparabilityGraphsDec (bitEncode pentagram) = false := by
  have hw : ¬ WellFormed pentagram := fun h => c5_not_isComparability (by
    have := h.2.1
    rwa [show (Graph pentagram)ᶜ = _ from pentagram_compl] at this)
  exact ⟨feasible_of_le _ le_rfl,
    by simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode, hw]⟩

/-- The one-vertex graph is a cocomparability graph and one bag covers it, but `K = 0` is
malformed. -/
example : PathwidthChordalGraphsFeasible ((1, [], 0) : PathwidthChordalGraphsInstance) ∧
    pathwidthCocomparabilityGraphsDec (bitEncode ((1, [], 0) : PathwidthChordalGraphsInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [], 0) : PathwidthChordalGraphsInstance) := fun h =>
    absurd h.2.2 (by decide)
  exact ⟨feasible_of_le _ le_rfl,
    by simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although one bag covers the graph. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) ∧
    PathwidthChordalGraphsFeasible ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) :=
  ⟨fun h => absurd h.1 (by decide), feasible_of_le _ le_rfl⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthCocomparabilityGraphsDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthCocomparabilityGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs
