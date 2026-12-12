/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TradingNetwork.TransferableUtilityExamples

/-!
# Tests for the examples of trading networks

With two trades between the same agents, the empty outcome is stable and no prices support it;
with complementary inputs, not even the empty outcome is stable, and no arrangement is a
competitive equilibrium.
-/

namespace MathlibExtTest.GameTheory.Matching.TradingNetwork.Examples

open MathlibExt.GameTheory.Matching.TradingNetwork TUTradingNetwork Examples

example : twoTrades.IsStable ∅ :=
  twoTrades_isStable_empty_and_not_exists_isCompetitiveEquilibrium.1

example (p : Fin 2 → ℝ) : ¬ twoTrades.IsCompetitiveEquilibrium ∅ p := fun h =>
  twoTrades_isStable_empty_and_not_exists_isCompetitiveEquilibrium.2 ⟨∅, p, h⟩

example : ¬ complementaryInputs.IsStable ∅ := fun h =>
  complementaryInputs_not_exists_isStable.1 ⟨∅, h⟩

example (Ψ : Finset (Fin 4)) (p : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsCompetitiveEquilibrium Ψ p := fun h =>
  complementaryInputs_not_exists_isStable.2 ⟨Ψ, p, h⟩

end MathlibExtTest.GameTheory.Matching.TradingNetwork.Examples
