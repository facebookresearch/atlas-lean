/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexComparabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)
open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeColoringInstance) :
    chromaticIndexComparabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ EdgeColoringFeasible i := by
  simp [chromaticIndexComparabilityDec, bitDecode_bitEncode]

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

/-- The path `0 - 1 - 2` needs two colors and is accepted with two. -/
example : chromaticIndexComparabilityDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, path_isComparability, by decide⟩
  have hf : EdgeColoringFeasible (3, [(0, 1), (1, 2)], 2) := ⟨[0, 1], rfl, by decide, by decide⟩
  simp [chromaticIndexComparabilityDec, bitDecode_bitEncode, hw, hf]

/-- With one color the path is a well-formed comparability instance whose two edges meet at
`1`: the decision problem rejects it. -/
example : chromaticIndexComparabilityDec
    (bitEncode ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, path_isComparability, by decide⟩
  have hf : ¬ EdgeColoringFeasible (3, [(0, 1), (1, 2)], 1) := by
    rintro ⟨c, hlen, hlt, hconf⟩
    rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
    have hx := hlt x (by simp)
    have hy := hlt y (by simp)
    dsimp only at hx hy
    exact hconf 0 (by decide) 1 (by decide) (by decide) (by decide) (by simp; omega)
  simp [chromaticIndexComparabilityDec, bitDecode_bitEncode, hw, hf]

/-- The 5-cycle has a 3-edge-coloring, but it is not a comparability graph: the comparability
clause rejects it. -/
example : EdgeColoringFeasible (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3) ∧
    chromaticIndexComparabilityDec (bitEncode
      ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3) : EdgeColoringInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3) :
      EdgeColoringInstance) := fun h => c5_not_isComparability h.2.1
  exact ⟨⟨[0, 1, 0, 1, 2], rfl, by decide, by decide⟩,
    by simp [chromaticIndexComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- The empty instance with `K = 0` is feasible, but the instance must have `0 < K`. -/
example : EdgeColoringFeasible (0, [], 0) ∧ ¬ WellFormed ((0, [], 0) : EdgeColoringInstance) :=
  ⟨⟨[], rfl, by simp, by simp⟩, fun h => absurd h.2.2 (by decide)⟩

/-- An edge listed in both directions is malformed for the underlying instance. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : EdgeColoringInstance) := fun h =>
  absurd h.1 (by unfold EdgeColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticIndexComparabilityDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [chromaticIndexComparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability
