/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetComparabilityDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DominatingSetInstance) :
    dominatingSetComparabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetComparabilityDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` is a comparability graph: orient both edges towards `1`. -/
private theorem path_isComparability :
    IsComparabilityGraph (Graph ((3, [(0, 1), (1, 2)], 1) : DominatingSetInstance)) := by
  have hso : IsStrictOrder (Fin 3) fun u v => v = 1 ∧ u ≠ 1 :=
    { irrefl := fun a h => h.2 h.1, trans := fun a b c h₁ h₂ => absurd h₁.1 h₂.2 }
  refine ⟨fun u v => v = 1 ∧ u ≠ 1, hso, fun u v => ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0` is not a comparability graph. Two consecutive edges
cannot both point forward, or transitivity would join two vertices at distance two; so the
direction of the edges alternates around the cycle, which has odd length. -/
private theorem c5_not_isComparability :
    ¬ IsComparabilityGraph
      (Graph ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 2) : DominatingSetInstance)) := by
  rintro ⟨r, hr, hadj⟩
  have adj : ∀ u v : Fin 5, r u v ∨ r v u ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]) := fun u v => by
    rw [← hadj]
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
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

/-- The middle vertex dominates the path `0 - 1 - 2`, a comparability graph: accepted with
`K = 1`. -/
example : dominatingSetComparabilityDec
    (bitEncode ((3, [(0, 1), (1, 2)], 1) : DominatingSetInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 1) : DominatingSetInstance) :=
    ⟨by unfold DominatingSet.WellFormed; decide, path_isComparability, by decide, by decide⟩
  have hf : DominatingSetFeasible ((3, [(0, 1), (1, 2)], 1) : DominatingSetInstance) := by
    refine ⟨{1}, by decide, fun v => ?_⟩
    fin_cases v
    · exact Or.inr ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]⟩
  simp [dominatingSetComparabilityDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices form a comparability graph that one vertex cannot dominate: the
well-formed instance is rejected with `K = 1`. -/
example : dominatingSetComparabilityDec
    (bitEncode ((2, [], 1) : DominatingSetInstance)) = false := by
  have hc : IsComparabilityGraph (Graph ((2, [], 1) : DominatingSetInstance)) :=
    ⟨fun _ _ => False, { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }, fun u v => by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  have hw : WellFormed ((2, [], 1) : DominatingSetInstance) :=
    ⟨by unfold DominatingSet.WellFormed; decide, hc, by decide, by decide⟩
  have hf : ¬ DominatingSetFeasible ((2, [], 1) : DominatingSetInstance) := by
    rintro ⟨S, hS, hdom⟩
    have mem : ∀ v : Fin 2, v ∈ S := fun v => by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
    have : (Finset.univ : Finset (Fin 2)) ⊆ S := fun v _ => mem v
    have := Finset.card_le_card this
    simp at this hS
    omega
  simp [dominatingSetComparabilityDec, bitDecode_bitEncode, hw, hf]

/-- The 5-cycle is dominated by `{0, 2}`, but it is not a comparability graph: the
comparability clause rejects it. -/
example : DominatingSetFeasible
      ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 2) : DominatingSetInstance) ∧
    dominatingSetComparabilityDec (bitEncode
      ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 2) : DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 2) :
      DominatingSetInstance) := fun h => c5_not_isComparability h.2.1
  refine ⟨⟨{0, 2}, by decide, fun v => ?_⟩,
    by simp [dominatingSetComparabilityDec, bitDecode_bitEncode, hw]⟩
  fin_cases v <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The bound must satisfy `0 < K ≤ n`: the empty graph with `K = 0`, and one vertex with
`K = 2`, are feasible but malformed. -/
example : DominatingSetFeasible ((0, [], 0) : DominatingSetInstance) ∧
    ¬ WellFormed ((0, [], 0) : DominatingSetInstance) ∧
    DominatingSetFeasible ((1, [], 2) : DominatingSetInstance) ∧
    ¬ WellFormed ((1, [], 2) : DominatingSetInstance) :=
  ⟨⟨∅, le_rfl, fun v => v.elim0⟩, fun h => absurd h.2.2.1 (by decide),
    ⟨{0}, by decide, fun v => Or.inl (by fin_cases v; simp)⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- A self-loop is malformed for the underlying DOMINATING SET instance. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : DominatingSetInstance) := fun h =>
  absurd h.1 (by unfold DominatingSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetComparabilityDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetComparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability
