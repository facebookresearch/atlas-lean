/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.QuantifiedAnnouncementsEncoding

/-! Two agents, `false` and `true`, with codes `0` and `1`, and the natural numbers as atoms. -/

namespace QuantifiedAnnouncementsEncodingTest

section Epistemic

open Cslib.Epistemic

example : agentSetCode (∅ : Set Bool) = 0 := by
  simpa using agentSetCode_coe (∅ : Finset Bool)

example : agentSetCode ({false} : Set Bool) = 1 := by
  rw [← Finset.coe_singleton, agentSetCode_coe]
  decide

private theorem agentSetCode_true : agentSetCode ({true} : Set Bool) = 2 := by
  rw [← Finset.coe_singleton, agentSetCode_coe]
  decide

private theorem agentSetCode_univ : agentSetCode (Set.univ : Set Bool) = 3 := by
  rw [← Finset.coe_univ, agentSetCode_coe]
  decide

-- `Nat.pair 0 3 = 3 * 3 + 0`.
example : (Formula.atom 3 : Formula ℕ Bool).code = 9 := by
  simp [Formula.code, Nat.pair]

-- `Nat.pair 1 0 = 1 * 1 + 1 + 0`.
example : (Formula.bot : Formula ℕ Bool).code = 2 := by
  simp [Formula.code, Nat.pair]

example : (Formula.know true .bot : Formula ℕ Bool).code = Nat.pair 3 (Nat.pair 1 2) := by
  simp [Formula.code, Nat.pair]

example : (Formula.common {true} (.atom 3) : Formula ℕ Bool).code = Nat.pair 4 (Nat.pair 2 9) := by
  simp [Formula.code, agentSetCode_true, Nat.pair]

-- Common knowledge in different groups gets different codes.
example : (Formula.common {true} .bot : Formula ℕ Bool).code ≠
    (Formula.common {false} .bot : Formula ℕ Bool).code := by
  intro h
  have := Formula.code_injective h
  simp only [Formula.common.injEq, and_true] at this
  exact Bool.false_ne_true (Set.singleton_eq_singleton_iff.mp this).symm

end Epistemic

section QuantifiedAnnouncements

open Cslib.Epistemic.QuantifiedAnnouncements

private def p₀ : StaticFormula ℕ Bool := ⟨.atom 0, trivial⟩

private def notP₀ : StaticFormula ℕ Bool :=
  ⟨(Cslib.Epistemic.Formula.atom 0).not, ⟨trivial, trivial⟩⟩

-- `Nat.pair 0 (Nat.pair 0 0) = Nat.pair 0 0 = 0`.
private theorem code_static_p₀ {kind : Kind} :
    (Formula.static p₀ : Formula ℕ Bool kind).code = 0 := by
  simp [Formula.code, Cslib.Epistemic.Formula.code, p₀, Nat.pair]

-- `Nat.pair 5 0 = 5 * 5 + 5 + 0`.
example : (Formula.arbitrary rfl (.static p₀) : APAL ℕ Bool).code = 30 := by
  rw [Formula.code, code_static_p₀]
  simp [Nat.pair]

example : (Formula.group rfl {true} (.static p₀) : GAL ℕ Bool).code =
    Nat.pair 6 (Nat.pair 2 0) := by
  rw [Formula.code, code_static_p₀, agentSetCode_true]

example : (Formula.coalition rfl Set.univ (.static p₀) : CAL ℕ Bool).code =
    Nat.pair 7 (Nat.pair 3 0) := by
  rw [Formula.code, code_static_p₀, agentSetCode_univ]

-- The negation of the extended language and the embedded epistemic negation get different codes.
example : (Formula.neg (.static p₀) : APAL ℕ Bool).code ≠
    (Formula.static notP₀ : APAL ℕ Bool).code := by
  intro h
  cases Formula.code_injective h

-- Knowledge of different agents gets different codes.
example : (Formula.know true (.static p₀) : CAL ℕ Bool).code ≠
    (Formula.know false (.static p₀) : CAL ℕ Bool).code := by
  intro h
  simp only [Formula.code, Nat.pair_eq_pair, Encodable.encode_true, Encodable.encode_false] at h
  exact one_ne_zero h.2.1

example (φ ψ : GAL ℕ Bool) (h : φ.code = ψ.code) : φ = ψ :=
  Formula.code_injective h

end QuantifiedAnnouncements

end QuantifiedAnnouncementsEncodingTest
