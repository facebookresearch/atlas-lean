/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetGirthNineHX85K14FreeDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetGirthNineHX85K14FreeDec, bitDecode_bitEncode]

/-- A single vertex dominates itself. -/
private theorem feasible_one (es : List (ℕ × ℕ)) :
    DominatingSet.DominatingSetFeasible ((1, es, 1) : DominatingSet.DominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ DominatingSet.DominatingSetFeasible ((2, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨S, hS, hdom⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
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

/-- A single vertex dominates itself. -/
example : dominatingSetGirthNineHX85K14FreeDec (bitEncode ((1, [], 1) : DominatingSet.DominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide, fun k hk _ => not_isIndContained _ _ (by simp; omega), not_isIndContained _ _ (by simp), not_isIndContained _ _ (by simp), not_isIndContained _ _ (by simp)⟩, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : DominatingSet.DominatingSetInstance) ∧
      dominatingSetGirthNineHX85K14FreeDec (bitEncode ((2, [], 1) : DominatingSet.DominatingSetInstance)) = false :=
  ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide, fun k hk _ => not_isIndContained _ _ (by simp; omega), not_isIndContained _ _ (by simp), not_isIndContained _ _ (by simp), not_isIndContained _ _ (by simp)⟩, by simp [dominatingSetGirthNineHX85K14FreeDec, bitDecode_bitEncode, infeasible_two]⟩

/-- The bound `0` is malformed. -/
example : dominatingSetGirthNineHX85K14FreeDec (bitEncode ((1, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.1 (by decide)
  simp [dominatingSetGirthNineHX85K14FreeDec, bitDecode_bitEncode, hw]

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : DominatingSet.DominatingSetInstance) :=
  fun h => absurd h.1 (by unfold DominatingSet.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetGirthNineHX85K14FreeDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetGirthNineHX85K14FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free
