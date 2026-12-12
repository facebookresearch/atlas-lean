/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConnectedDominatingSetInstance) :
    connectedDominatingSetDec (bitEncode i) = true ↔ WellFormed i ∧ ConnectedDominatingSetFeasible i := by
  simp [connectedDominatingSetDec, bitDecode_bitEncode]

/-- A single vertex dominates itself, and the subgraph it induces is connected. -/
private theorem feasible_one (es : List (ℕ × ℕ)) (K : ℕ) (hK : 1 ≤ K) :
    ConnectedDominatingSetFeasible ((1, es, K) : ConnectedDominatingSetInstance) := by
  have : Nonempty (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1)) := ⟨⟨0, by simp⟩⟩
  exact ⟨Finset.univ, by simpa using hK, fun v => Or.inl (Finset.mem_univ v),
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩⟩

/-- A single vertex is a connected dominating set of size `1`. -/
example :
    connectedDominatingSetDec (bitEncode ((1, [], 1) : ConnectedDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_one _ _ le_rfl⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ ConnectedDominatingSetFeasible
    ((2, [], 1) : ConnectedDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : ConnectedDominatingSetInstance) ∧
      connectedDominatingSetDec (bitEncode ((2, [], 1) : ConnectedDominatingSetInstance)) =
        false :=
  ⟨by unfold WellFormed; decide, by
    simp [connectedDominatingSetDec, bitDecode_bitEncode, infeasible_two]⟩

/-- A self-loop is malformed, although its graph, a single vertex, is dominated by itself. -/
example :
    ConnectedDominatingSetFeasible ((1, [(0, 0)], 1) : ConnectedDominatingSetInstance) ∧
      connectedDominatingSetDec
        (bitEncode ((1, [(0, 0)], 1) : ConnectedDominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : ConnectedDominatingSetInstance) := by
    unfold WellFormed; decide
  exact ⟨feasible_one _ _ le_rfl, by simp [connectedDominatingSetDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : connectedDominatingSetDec [true] = false := by
  have h : bitDecode (α := ConnectedDominatingSetInstance) [true] = none := rfl
  simp [connectedDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
