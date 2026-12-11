/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for primary and secondary 5-Carmichael prime products

Under the stated prime k-tuples conjecture, we test both primary products and the
strict secondary condition at x = 4, and derive prime quadruples above every bound.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026),
Article A102, Theorem 8 (`integers-2026-A102-thm-8`).
-/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory
namespace AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples

/-- The precise prime k-tuples hypothesis used by the main theorem. -/
private def PrimeTuples : Prop :=
  ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
    {x : ℕ | ∀ ab ∈ l,
      0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite

/-- The first primary product at x = 4, assuming the prime k-tuples conjecture. -/
theorem first_primary (hk : PrimeTuples) : IsPrimaryDCarmichael 5 15748561 := by
  exact ((primaryFiveCarmichael_pairs_of_primeKTuples hk).1 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- The second primary product at x = 4, assuming the prime k-tuples conjecture. -/
theorem second_primary (hk : PrimeTuples) : IsPrimaryDCarmichael 5 15786647 := by
  exact ((primaryFiveCarmichael_pairs_of_primeKTuples hk).1 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1

/-- At x = 4 the four-factor product is secondary and fails the primary condition,
assuming the prime k-tuples conjecture. -/
theorem strictly_secondary (hk : PrimeTuples) :
    IsSecondaryDCarmichael 5 13055557069 ∧ ¬ IsPrimaryDCarmichael 5 13055557069 := by
  have h : IsSecondaryDCarmichael 5 13055557069 :=
    ((primaryFiveCarmichael_pairs_of_primeKTuples hk).1 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  refine ⟨h, ?_⟩
  intro hprimary
  obtain ⟨p, hp, hstrict⟩ := h.2.2
  exact (not_lt_of_ge (hprimary.2 p hp)) hstrict

/-- Assuming the prime k-tuples conjecture, there is a simultaneous prime quadruple
with parameter greater than any prescribed bound. -/
theorem prime_quadruple_above (hk : PrimeTuples) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ (30 * x + 17).Prime ∧ (30 * x + 19).Prime ∧
      (180 * x + 107).Prime ∧ (180 * x + 109).Prime := by
  obtain ⟨x, hx, hB⟩ := (primaryFiveCarmichael_pairs_of_primeKTuples hk).2.exists_gt B
  exact ⟨x, hB, hx⟩

end AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
end MathlibExtTest.NumberTheory
