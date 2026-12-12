/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SolovayStrassen
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # Tests for the Solovay–Strassen theorem -/

open MetaMathlibExt

-- A prime square: the nonwitnesses among the integer representatives are exactly 1 and 8.
example (a : ℤ) (h₁ : 1 ≤ a) (h₂ : a < 9) : IsEulerPseudoprime a 9 ↔ a = 1 ∨ a = 8 := by
  have ho : Odd (9 : ℕ) := ⟨4, rfl⟩
  have hc : ¬Nat.Prime 9 := by decide
  interval_cases a <;> norm_num [IsEulerPseudoprime, ho, hc, Int.ModEq, Int.gcd]

-- A Carmichael number: the base passes even the half-power test with sign +1,
-- but it is coprime and the required Jacobi sign is -1.
set_option exponentiation.threshold 280 in
example : Int.gcd 188 561 = 1 ∧ (188 : ℤ) ^ 280 ≡ 1 [ZMOD 561] ∧ jacobiSym 188 561 = -1 := by
  exact ⟨by decide, by decide, by norm_num⟩
