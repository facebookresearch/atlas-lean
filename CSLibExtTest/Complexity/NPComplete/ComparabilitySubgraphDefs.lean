/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ComparabilitySubgraphInstance) :
    comparabilitySubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ ComparabilitySubgraphFeasible i := by
  simp [comparabilitySubgraphDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` is a comparability graph: orient both edges towards `1`. -/
private theorem path_isComparability :
    IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]) := by
  have hso : IsStrictOrder (Fin 3) fun u v => v = 1 ∧ u ≠ 1 :=
    { irrefl := fun a h => h.2 h.1, trans := fun a b c h₁ h₂ => absurd h₁.1 h₂.2 }
  refine ⟨fun u v => v = 1 ∧ u ≠ 1, hso, fun u v => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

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

/-- The path `0 - 1 - 2 - 3 - 4` is a comparability graph: orient every edge towards its odd
end, so no two oriented edges chain. -/
private theorem p5_isComparability :
    IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4)]) := by
  have hadj : ∀ u v : Fin 5,
      (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4)]).Adj u v ↔
        (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u := fun u v => by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hso : IsStrictOrder (Fin 5)
      fun u v => ((u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u) ∧ (v : ℕ) % 2 = 1 :=
    { irrefl := fun a h => by omega, trans := fun a b c h₁ h₂ => by omega }
  exact ⟨_, hso, fun u v => by rw [hadj]; omega⟩

/-- The empty edge list spans a comparability graph. -/
private theorem empty_isComparability (n : ℕ) :
    IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph n []) :=
  ⟨fun _ _ => False, { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }, fun u v => by
    simp [Cslib.Complexity.Karp.edgeGraph]⟩

/-- The path `0 - 1 - 2` is itself a comparability graph with both edges: accepted with
`K = 2`. -/
example : comparabilitySubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : ComparabilitySubgraphInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : ComparabilitySubgraphInstance) := by
    unfold WellFormed; decide
  have hf : ComparabilitySubgraphFeasible ((3, [(0, 1), (1, 2)], 2) :
      ComparabilitySubgraphInstance) :=
    ⟨[(0, 1), (1, 2)], List.Sublist.refl _, le_rfl, path_isComparability⟩
  simp [comparabilitySubgraphDec, bitDecode_bitEncode, hw, hf]

/-- Keeping all five edges of the 5-cycle leaves the 5-cycle, which is not a comparability
graph: the well-formed instance is rejected with `K = 5`. -/
example : comparabilitySubgraphDec (bitEncode
    ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 5) : ComparabilitySubgraphInstance)) =
      false := by
  have hw : WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 5) :
      ComparabilitySubgraphInstance) := by
    unfold WellFormed; decide
  have hf : ¬ ComparabilitySubgraphFeasible
      ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 5) : ComparabilitySubgraphInstance) := by
    rintro ⟨es, hs, hlen, hc⟩
    rw [hs.eq_of_length_le hlen] at hc
    exact c5_not_isComparability hc
  simp [comparabilitySubgraphDec, bitDecode_bitEncode, hw, hf]

/-- Dropping the edge `{0, 4}` of the 5-cycle leaves a path, a comparability graph: accepted
with `K = 4`. -/
example : comparabilitySubgraphDec (bitEncode
    ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 4) : ComparabilitySubgraphInstance)) =
      true := by
  have hw : WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 4) :
      ComparabilitySubgraphInstance) := by
    unfold WellFormed; decide
  have hf : ComparabilitySubgraphFeasible
      ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 4) : ComparabilitySubgraphInstance) :=
    ⟨[(0, 1), (1, 2), (2, 3), (3, 4)], by decide, le_rfl, p5_isComparability⟩
  simp [comparabilitySubgraphDec, bitDecode_bitEncode, hw, hf]

/-- The bound `0` is met by the empty sublist, but the instance must have `0 < K`. -/
example : ComparabilitySubgraphFeasible ((2, [(0, 1)], 0) : ComparabilitySubgraphInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : ComparabilitySubgraphInstance) :=
  ⟨⟨[], List.nil_sublist _, le_rfl, empty_isComparability 2⟩, by unfold WellFormed; decide⟩

/-- A bound above the number of listed edges is malformed. -/
example : ¬ WellFormed ((3, [(0, 1)], 2) : ComparabilitySubgraphInstance) := by
  unfold WellFormed; decide

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : ComparabilitySubgraphInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : comparabilitySubgraphDec [true] = false := by
  have h : bitDecode (α := ComparabilitySubgraphInstance) [true] = none := rfl
  simp [comparabilitySubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph
