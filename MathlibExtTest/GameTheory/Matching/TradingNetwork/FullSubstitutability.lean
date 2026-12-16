/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TradingNetwork.FullSubstitutability
import Mathlib.Tactic.NormNum

/-!
# Tests for full substitutability in trading networks

The indicator of a set of trades is `1` on the agent's inputs, `-1` on its outputs and `0` on the
trades it does not hold, and the choice and indicator languages each give the demand language.
-/

namespace MathlibExtTest.GameTheory.Matching.TradingNetwork.FullSubstitutability

open MathlibExt.GameTheory.Matching.TradingNetwork TUTradingNetwork Finset

/-- Agent `0` sells the one trade to agent `1`, with no value either way. -/
noncomputable def oneTrade : TUTradingNetwork (Fin 2) (Fin 1) where
  seller _ := 0
  buyer _ := 1
  seller_ne_buyer _ := by decide
  val _ _ := ((0 : ℝ) : WithBot ℝ)
  val_eq _ _ := rfl
  val_empty_ne_bot _ := by simp

example : oneTrade.indicator 1 {0} 0 = 1 := by simp [indicator, oneTrade]

example : oneTrade.indicator 0 {0} 0 = -1 := by simp [indicator, oneTrade]

example : oneTrade.indicator 0 ∅ 0 = 0 := by simp [indicator]

example {I Ω : Type*} [DecidableEq I] [DecidableEq Ω] [Fintype Ω] (N : TUTradingNetwork I Ω)
    (i : I) (h : N.IsChoiceFullySubstitutable i) : N.IsDemandFullySubstitutable i :=
  (isDemandFullySubstitutable_of_choice_or_indicator i).1 h

example {I Ω : Type*} [DecidableEq I] [DecidableEq Ω] [Fintype Ω] (N : TUTradingNetwork I Ω)
    (i : I) (h : N.IsIndicatorFullySubstitutable i) : N.IsDemandFullySubstitutable i :=
  (isDemandFullySubstitutable_of_choice_or_indicator i).2 h

end MathlibExtTest.GameTheory.Matching.TradingNetwork.FullSubstitutability
