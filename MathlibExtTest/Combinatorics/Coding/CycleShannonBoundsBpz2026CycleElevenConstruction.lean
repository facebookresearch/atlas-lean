/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleElevenConstruction
import Mathlib.Data.Fin.VecNotation

/-! # Regression tests for the eleven-cycle construction and capacity bound -/

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

-- Decode the first five published base words (5, 7, 11, 26, 28) with the low digit first.
private def c11Sample : Finset (Fin 3 → ZMod 11) :=
  {![5, 0, 0], ![7, 0, 0], ![0, 1, 0], ![4, 2, 0], ![6, 2, 0]}

example : IsCycleCode 11 c11Sample ∧ c11Sample.card = 5 := by
  rw [isCycleCode_iff_eq_of_confusable]
  decide +kernel

-- The square of the small tuple from Example 1: one core pair, two horizontal words
-- and two vertical words. Check the words themselves, not the profile formula.
private def c5Square : Finset (Fin 2 → ZMod 5) :=
  {![2, 2], ![1, 0], ![3, 4], ![4, 1], ![0, 3]}

example : ENNReal.rpow 5 ((2 : ℝ)⁻¹) ≤ shannonCapacityCycle 5 := by
  apply cycleConstruction_implies_lowerBound 5 2 5 (by decide)
  refine ⟨c5Square, ?_, by decide⟩
  rw [isCycleCode_iff_eq_of_confusable]
  decide +kernel

-- Exact decimal size from the profile and product schedule in §3, "The cycle C11".
-- The public computation rule supplies the inputs to the final squaring, not this decimal.
example : bpzC11Pi58.code.toNat =
    (8822217441006320056747696180139337350114195327 * 10 ^ 40 +
      1131549428010250540101885027615571257212) * 10 ^ 40 +
      8940587489665742428394773529899847139897 := by
  rw [bpz_c11_pi58_code_toNat]
  decide +kernel

example : ∃ A : Finset (Fin 174 → ZMod 11), IsCycleCode 11 A ∧ A.card = bpzC11Pi58.code.toNat :=
  bpz2026CycleElevenConstruction

example : ENNReal.rpow (bpzC11Pi58.code.toNat : ENNReal) ((174 : ℝ)⁻¹) ≤ shannonCapacityCycle 11 :=
  bpz2026CycleElevenLowerBound

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
