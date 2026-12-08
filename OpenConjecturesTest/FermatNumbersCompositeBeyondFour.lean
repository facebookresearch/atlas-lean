/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.NumberTheory.FermatNumbersCompositeBeyondFour.Statement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.FermatNumbersCompositeBeyondFour

open OpenConjectures.NumberTheory.FermatNumbersCompositeBeyondFour

/-- The exponent is iterated, rather than doubled. -/
example : Nat.fermatNumber 0 = 3 := rfl
example : Nat.fermatNumber 3 = 257 := rfl
example : Nat.Prime (Nat.fermatNumber 4) := by norm_num [Nat.fermatNumber]
example : 641 ∣ Nat.fermatNumber 5 := by norm_num [Nat.fermatNumber]

/-- Starting at four would incorrectly exclude the last known Fermat prime. -/
theorem threshold_guard : ¬ (∀ n : ℕ, 4 ≤ n → ¬ Nat.Prime (Nat.fermatNumber n)) := by
  intro h
  exact h 4 (by omega) (by norm_num [Nat.fermatNumber])

/-- Reindex the universal tail as F_(5+k), retaining every index beyond four. -/
theorem source_tail : conjecture ↔ ∀ k : ℕ, ¬ Nat.Prime (Nat.fermatNumber (5 + k)) := by
  constructor
  · intro h k
    exact h (5 + k) (by omega)
  · intro h n hn
    have he : 5 + (n - 5) = n := by omega
    simpa only [he] using h (n - 5)

/-- Non-primality means a proper divisor at least two, since every Fermat number is at least three. -/
theorem composite_characterization (n : ℕ) : ¬ Nat.Prime (Nat.fermatNumber n) ↔
    ∃ d : ℕ, 2 ≤ d ∧ d < Nat.fermatNumber n ∧ d ∣ Nat.fermatNumber n := by
  have hn2 : 2 ≤ Nat.fermatNumber n := (Nat.three_le_fermatNumber n).trans' (by omega)
  simp [Nat.prime_def_lt', hn2]

end OpenConjecturesTest.FermatNumbersCompositeBeyondFour
