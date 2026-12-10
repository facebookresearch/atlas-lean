/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegularDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegular

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
  (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConnectedDominatingSetInstance) :
    connectedDominatingSetFourRegularDec (bitEncode i) = true ↔ WellFormed i ∧ ConnectedDominatingSetFeasible i := by
  simp [connectedDominatingSetFourRegularDec, bitDecode_bitEncode]

/-- The complete graph on five vertices, as an edge list. -/
private abbrev k5 (K : ℕ) : ConnectedDominatingSetInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], K)

open Classical in
/-- Every vertex of the complete graph on five vertices has degree `4`. -/
private theorem isRegular_k5 : (Graph (k5 1)).IsRegularOfDegree 4 := by
  intro v
  have h : (Graph (k5 1)).neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    fin_cases v <;> fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  simp

/-- In the complete graph on five vertices, any vertex dominates the rest. -/
example : connectedDominatingSetFourRegularDec (bitEncode (k5 1)) = true := by
  have : Nonempty (↑({0} : Finset (Fin 5)) : Set (Fin 5)) := ⟨⟨0, by simp⟩⟩
  refine (dec_bitEncode _).2 ⟨⟨by unfold ConnectedDominatingSet.WellFormed; decide, by decide,
    by decide, isRegular_k5⟩, {0}, by simp, fun v => ?_, ⟨fun u v => ?_⟩⟩
  · by_cases hv : v = 0
    · exact Or.inl (by simp [hv])
    · refine Or.inr ⟨0, by simp, ?_⟩
      fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  · obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    subst hu hv
    rfl

/-- The graph on one vertex is not `4`-regular, so it is malformed here. -/
example :
    connectedDominatingSetFourRegularDec
        (bitEncode ((1, [], 1) : ConnectedDominatingSetInstance)) = false := by
  open Classical in
  have hw : ¬ WellFormed ((1, [], 1) : ConnectedDominatingSetInstance) := by
    rintro ⟨-, -, -, h⟩
    have hlt := SimpleGraph.degree_lt_card_verts
      (G := Graph ((1, [], 1) : ConnectedDominatingSetInstance)) 0
    rw [h 0] at hlt
    simp at hlt
  simp [connectedDominatingSetFourRegularDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : connectedDominatingSetFourRegularDec [true] = false := by
  have h : bitDecode (α := ConnectedDominatingSetInstance) [true] = none := rfl
  simp [connectedDominatingSetFourRegularDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegular
