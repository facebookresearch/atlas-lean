/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TradingNetwork.TransferableUtility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for trading networks with transferable utility

One trade from a seller with cost `1` to a buyer with value `2`: at the price `3/2` both agents
demand the trade, so trading it is a competitive equilibrium, its trade is efficient and its
outcome is stable. Strongly group stable outcomes are stable.
-/

namespace MathlibExtTest.GameTheory.Matching.TradingNetwork

open MathlibExt.GameTheory.Matching.TradingNetwork TUTradingNetwork Finset

/-- Agent `0` sells the one trade to agent `1`; selling it costs `0` one, and buying it is worth
two to `1`. -/
noncomputable def oneTrade : TUTradingNetwork (Fin 2) (Fin 1) where
  seller _ := 0
  buyer _ := 1
  seller_ne_buyer _ := by decide
  val i Ψ := if Ψ = ∅ then ((0 : ℝ) : WithBot ℝ) else if i = 0 then ((-1 : ℝ) : WithBot ℝ)
    else ((2 : ℝ) : WithBot ℝ)
  val_eq i Ψ := by
    rw [filter_true_of_mem fun ω _ => by fin_cases i <;> simp]
  val_empty_ne_bot i := by simp

/-- The sets of trades are `∅` and `{0}`. -/
theorem finset_fin_one (Ψ : Finset (Fin 1)) : Ψ = ∅ ∨ Ψ = {0} := by
  rcases Ψ.eq_empty_or_nonempty with h | ⟨ω, hω⟩
  · exact Or.inl h
  · refine Or.inr (eq_singleton_iff_unique_mem.2 ⟨Subsingleton.elim ω 0 ▸ hω, fun x _ => ?_⟩)
    exact Subsingleton.elim x 0

theorem oneTrade_isCompetitiveEquilibrium :
    oneTrade.IsCompetitiveEquilibrium {0} fun _ => 3 / 2 := by
  intro i
  have hinv : ∀ ω, oneTrade.Involves i ω := fun ω => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hf : ({0} : Finset (Fin 1)).filter (oneTrade.Involves i) = {0} :=
    filter_true_of_mem fun ω _ => hinv ω
  rw [hf]
  refine ⟨fun ω _ => mem_filter.2 ⟨mem_univ _, hinv ω⟩, fun Φ _ => ?_⟩
  rcases finset_fin_one Φ with rfl | rfl
  · fin_cases i
    · simp [utility_outcomeOf, oneTrade]
      norm_cast
      norm_num
    · simp [utility_outcomeOf, oneTrade]
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]
      norm_num
  · exact le_rfl

example : oneTrade.IsEfficient {0} :=
  (isEfficient_and_isStable_of_isCompetitiveEquilibrium oneTrade_isCompetitiveEquilibrium).1

example : oneTrade.IsStable {((0 : Fin 1), (3 / 2 : ℝ))} := by
  simpa [outcomeOf] using
    (isEfficient_and_isStable_of_isCompetitiveEquilibrium oneTrade_isCompetitiveEquilibrium).2

example {I Ω : Type*} [DecidableEq I] [DecidableEq Ω] (N : TUTradingNetwork I Ω)
    {A : Finset (Ω × ℝ)} (h : N.IsStronglyGroupStable A) : N.IsStable A :=
  h.isStable

end MathlibExtTest.GameTheory.Matching.TradingNetwork
