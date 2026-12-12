/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentDominatingSet.IndependentDominatingSetInstance) :
    independentDominatingSetTwoP3FreeDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentDominatingSet.IndependentDominatingSetFeasible i := by
  simp [independentDominatingSetTwoP3FreeDec, bitDecode_bitEncode]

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

/-- A graph on fewer vertices than `H` has no induced copy of `H`. -/
private theorem not_isIndContained {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (G : SimpleGraph (Fin n)) (h : n < Fintype.card V) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- A single vertex is an independent set that dominates itself. -/
example : independentDominatingSetTwoP3FreeDec (bitEncode ((1, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold IndependentDominatingSet.WellFormed; decide, not_isIndContained _ _ (by simp), by decide, by decide⟩, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) ∧
      independentDominatingSetTwoP3FreeDec (bitEncode ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false :=
  ⟨⟨by unfold IndependentDominatingSet.WellFormed; decide, not_isIndContained _ _ (by simp), by decide, by decide⟩, by simp [independentDominatingSetTwoP3FreeDec, bitDecode_bitEncode, infeasible_two]⟩

/-- A bound above the number of vertices is malformed. -/
example : independentDominatingSetTwoP3FreeDec (bitEncode ((1, [], 2) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : IndependentDominatingSet.IndependentDominatingSetInstance) := fun h => absurd h.2.2.2 (by decide)
  simp [independentDominatingSetTwoP3FreeDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentDominatingSetTwoP3FreeDec [true] = false := by
  have h : bitDecode (α := IndependentDominatingSet.IndependentDominatingSetInstance) [true] = none := rfl
  simp [independentDominatingSetTwoP3FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
