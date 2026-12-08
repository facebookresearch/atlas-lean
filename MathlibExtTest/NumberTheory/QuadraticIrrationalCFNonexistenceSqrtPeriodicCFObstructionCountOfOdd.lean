/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfOdd
import Mathlib.Tactic.NormNum

/-!
# Tests of odd-period square-root obstruction counts

Periods seven and nine have respectively three and five unrealizable parity
patterns. These instances exercise odd and even half-lengths.

Source: Jun Ho Lee, *Nonexistence of the Continued Fraction of a Quadratic Irrational
Number with a Given Sequence*, INTEGERS 26 (2026), Article A69, Theorem 3.
-/

namespace MathlibExtTest.NumberTheory
namespace QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfOdd

open MetaMathlibExt

example :
    Set.ncard {v : Fin (7 / 2) → ZMod 2 | ¬∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < 7 → 0 < a i) ∧ (∀ i, 1 ≤ i → i < 7 → a i = a (7 - i)) ∧
      (∀ j : Fin (7 / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) ∧
      ∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a 7 (2 * a₀)} = 3 := by
  have h := sqrt_periodicCF_obstruction_count_of_odd 7 (by decide) (by decide)
  norm_num only at h
  omega

example :
    Set.ncard {v : Fin (9 / 2) → ZMod 2 | ¬∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < 9 → 0 < a i) ∧ (∀ i, 1 ≤ i → i < 9 → a i = a (9 - i)) ∧
      (∀ j : Fin (9 / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) ∧
      ∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a 9 (2 * a₀)} = 5 := by
  have h := sqrt_periodicCF_obstruction_count_of_odd 9 (by decide) (by decide)
  norm_num only at h
  omega

end QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfOdd
end MathlibExtTest.NumberTheory
