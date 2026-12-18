/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarlitzPowerSumCongruence

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open MetaMathlibExt Finset

example : (∑ j ∈ range 27, (j : ℤ)^4) ≡ -9 [ZMOD 27] :=
  prime_power_block_power_sum 3 4 2 1 (by decide) (by decide) (Or.inl (by decide)) (by decide)

example : (∑ j ∈ range 12, (j : ℤ)^2) ≡ -10 [ZMOD 12] := by
  have hp : (12 : ℕ).primeFactors = {2,3} := by
    ext p
    simp only [Nat.mem_primeFactors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h₁,h₂,-⟩
      have := Nat.le_of_dvd (by decide : 0 < 12) h₂
      interval_cases p <;> revert h₁ h₂ <;> decide
    · rintro (rfl | rfl) <;> decide
  have h := carlitz_von_staudt_power_sum 12 2 (by decide) (by decide) (by decide)
  rw [hp] at h; exact h.trans (by decide)
