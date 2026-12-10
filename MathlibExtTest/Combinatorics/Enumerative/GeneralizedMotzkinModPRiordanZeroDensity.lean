/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPRiordanZeroDensity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for zero density of Riordan numbers modulo a prime

The density is one at the prime three and one fourth at the prime five. The tests also check
that neither hypothesis of the density theorem applies at the prime two.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 7.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPRiordanZeroDensity

open MetaMathlibExt

private theorem initial_values (r : ℕ) (hr : r < 5) :
    centralTrinomial 1 1 r = ([1, 1, 3, 7, 19] : List ℤ)[r]! := by
  have h := congrArg (fun l : List ℤ => l[r]!) centralTrinomial_one_one_values
  interval_cases r <;> simpa using h

private theorem density_three : ({n | riordanNumber n ≡ 0 [ZMOD 3]} : Set ℕ).HasDensity 1 := by
  apply (riordan_zero_density 3 Nat.prime_three).1
  refine ⟨2, by norm_num, ?_⟩
  rw [initial_values 2 (by norm_num)]
  decide

private theorem density_five : ({n | riordanNumber n ≡ 0 [ZMOD 5]} : Set ℕ).HasDensity (1 / 4) ∧
    (1 : ℝ) / ((5 - 1 : ℕ) : ℝ) ≤ 1 / 4 := by
  have hT : ∀ r < 5, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD (5 : ℕ)]) := by
    intro r hr
    rw [initial_values r hr]
    interval_cases r <;> decide
  have h := (riordan_zero_density 5 Nat.prime_five).2 hT (by norm_num)
  have hrange : Finset.range (5 - 1) = {0, 1, 2, 3} := by decide
  simp only [hrange, Finset.filter_insert, Finset.filter_singleton, Nat.reduceSub,
    Nat.reduceAdd] at h
  norm_num [initial_values, Int.ModEq] at h
  exact ⟨by simpa [Int.ModEq] using h, by norm_num⟩

private theorem modulus_two_hypotheses :
    (¬∃ r < 2, centralTrinomial 1 1 r ≡ 0 [ZMOD 2]) ∧ ¬(2 < (2 : ℕ)) := by
  constructor
  · rintro ⟨r, hr, h⟩
    rw [initial_values r (by omega)] at h
    interval_cases r <;> exact absurd h (by decide)
  · omega

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPRiordanZeroDensity
