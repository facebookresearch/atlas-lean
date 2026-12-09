/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentDominatingSet.IndependentDominatingSetInstance) :
    independentDominatingSetHereditarySatDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentDominatingSet.IndependentDominatingSetFeasible i := by
  simp [independentDominatingSetHereditarySatDec, bitDecode_bitEncode]

/-- A single vertex is an independent set that dominates itself. -/
private theorem feasible_one (es : List (ℕ × ℕ)) : IndependentDominatingSet.IndependentDominatingSetFeasible ((1, es, 1) : IndependentDominatingSet.IndependentDominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v),
    fun u _ v _ h => absurd (Subsingleton.elim u v) h⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ IndependentDominatingSet.IndependentDominatingSetFeasible ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- A single vertex is an independent set that dominates itself. -/
example : independentDominatingSetHereditarySatDec (bitEncode ((1, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold IndependentDominatingSet.WellFormed; decide, ⟨∅, by simp, fun v w _ _ _ _ h => by simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h, fun a b c _ _ _ h => by simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩, by decide, by decide⟩, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) ∧
      independentDominatingSetHereditarySatDec (bitEncode ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false :=
  ⟨⟨by unfold IndependentDominatingSet.WellFormed; decide, ⟨∅, by simp, fun v w _ _ _ _ h => by simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h, fun a b c _ _ _ h => by simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩, by decide, by decide⟩, by simp [independentDominatingSetHereditarySatDec, bitDecode_bitEncode, infeasible_two]⟩

/-- The bound `0` is malformed. -/
example : independentDominatingSetHereditarySatDec (bitEncode ((1, [], 0) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : IndependentDominatingSet.IndependentDominatingSetInstance) := fun h => absurd h.2.2.1 (by decide)
  simp [independentDominatingSetHereditarySatDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentDominatingSetHereditarySatDec [true] = false := by
  have h : bitDecode (α := IndependentDominatingSet.IndependentDominatingSetInstance) [true] = none := rfl
  simp [independentDominatingSetHereditarySatDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
