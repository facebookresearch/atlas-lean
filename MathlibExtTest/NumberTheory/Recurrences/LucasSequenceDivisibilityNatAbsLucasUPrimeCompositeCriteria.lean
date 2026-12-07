/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityNatAbsLucasUPrimeCompositeCriteria
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters

/-!
# Tests for prime-index Lucas compositeness criteria

The square-parameter and plus criteria are exercised at `(P, Q) = (4, 1)` and `p = 5`.
The minus criterion is exercised at `(3, 1)` and `p = 7`.
For `(1, 2)`, the negative-discriminant criterion gives arbitrarily large prime indices
with the strict bound. The pairs `(1, -2)` and `(1, -1)` exercise the two exceptional cases.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 5.1 (i)–(iii).
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityNatAbsLucasUPrimeCompositeCriteria

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (h4 : L.p ^ 2 ≠ 4 * L.q) (h1 : L.p ^ 2 ≠ L.q)
    (h2 : L.p ^ 2 ≠ 2 * L.q) (h3 : L.p ^ 2 ≠ 3 * L.q) :
    IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun a b hab hprod hfin => ?_⟩
  have h := lucas_degenerate_cases L.p L.q a b hab hprod (lucasU L) (lucasV L)
    ⟨rfl, rfl, lucasU_add_two L⟩ rfl rfl (lucasV_add_two L) (Or.inr hfin)
  rcases h with ⟨hq, _⟩ | ⟨m, _, h | h | h | h | h⟩
  · exact L.q_ne_zero hq
  · rcases h with ⟨_, hp, hq, _⟩
    apply h4
    rw [hp, hq]
    ring
  · exact hP h.2.1
  · rcases h with ⟨_, hp, hq, _⟩
    apply h1
    rw [hp, hq]
  · rcases h with ⟨_, hp, hq, _⟩
    apply h2
    rw [hp, hq]
    ring
  · rcases h with ⟨_, hp, hq, _⟩
    apply h3
    rw [hp, hq]
    ring

private def threeOne : LucasSequenceParams := ⟨3, 1, by decide⟩

private theorem threeOne_nondegenerate : IsNondegenerateLucasPair threeOne.p threeOne.q := by
  apply nondegenerate <;> norm_num [threeOne]

private def fourOne : LucasSequenceParams := ⟨4, 1, by decide⟩

private theorem fourOne_nondegenerate : IsNondegenerateLucasPair fourOne.p fourOne.q := by
  apply nondegenerate <;> norm_num [fourOne]

example : 1 < (209 : ℕ) ∧ ¬ (209 : ℕ).Prime ∧ 2 ≤ (209 : ℕ).primeFactors.card := by
  have h := (natAbs_lucasU_prime_composite_criteria fourOne fourOne_nondegenerate
    (by decide)).1 5 (by norm_num) (by decide) (by decide) ⟨1, rfl⟩ (by decide)
  have hvalue : (lucasU fourOne 5).natAbs = 209 := by decide
  simpa only [hvalue] using h

example : (11 : ℕ) < 209 ∧ (11 : ℕ) ∣ 209 := by
  have h := (natAbs_lucasU_prime_composite_criteria fourOne fourOne_nondegenerate
    (by decide)).2.1 5 (by norm_num) (by decide) (by decide) (by norm_num)
      (by norm_num [fourOne]) (by norm_num [fourOne])
  have hbound := h.2 (by decide) (by decide)
  have hvalue : (lucasU fourOne 5).natAbs = 209 := by decide
  simpa only [hvalue] using And.intro hbound (h.1 hbound)

example : (13 : ℕ) < 377 ∧ (13 : ℕ) ∣ 377 := by
  have h := (natAbs_lucasU_prime_composite_criteria threeOne threeOne_nondegenerate
    (by decide)).2.2.2 7 (by norm_num) (by decide) (by decide) (by norm_num)
      (by norm_num [threeOne]) (by norm_num [threeOne])
  have hbound := h.2 (by decide) (by decide)
  have hvalue : (lucasU threeOne 7).natAbs = 377 := by decide
  simpa only [hvalue] using And.intro hbound (h.1 hbound)

private def oneTwo : LucasSequenceParams := ⟨1, 2, by decide⟩

example : ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ 2 * p + 1 < (lucasU oneTwo p).natAbs := by
  have hL : IsNondegenerateLucasPair oneTwo.p oneTwo.q := by
    apply nondegenerate <;> norm_num [oneTwo]
  obtain ⟨C, hC⟩ := (natAbs_lucasU_prime_composite_criteria oneTwo hL
    (by decide)).2.2.1 (by decide)
  intro N
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max C N)
  exact ⟨p, (le_max_right C N).trans hge, hp, hC p hp ((le_max_left C N).trans hge)⟩

private def oneNegTwo : LucasSequenceParams := ⟨1, -2, by decide⟩

example : (lucasU oneNegTwo 5).natAbs = 11 ∧
    (5 = (5 : ℕ) ∧ |oneNegTwo.p| = 1 ∧ oneNegTwo.q = -2) := by
  refine ⟨by decide, ?_⟩
  have hL : IsNondegenerateLucasPair oneNegTwo.p oneNegTwo.q := by
    apply nondegenerate <;> norm_num [oneNegTwo]
  have h := (natAbs_lucasU_prime_composite_criteria oneNegTwo hL (by decide)).2.1
    5 (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num [oneNegTwo]) (by norm_num [oneNegTwo])
  by_contra he
  have hbound := h.2 (by decide) he
  norm_num [oneNegTwo, lucasU] at hbound

example : (lucasU fibonacciLucasParams 7).natAbs = 13 ∧
    (7 = (7 : ℕ) ∧ |fibonacciLucasParams.p| = 1 ∧ fibonacciLucasParams.q = -1) := by
  refine ⟨by decide, ?_⟩
  have hL : IsNondegenerateLucasPair fibonacciLucasParams.p fibonacciLucasParams.q := by
    apply nondegenerate <;> norm_num [fibonacciLucasParams]
  have h := (natAbs_lucasU_prime_composite_criteria fibonacciLucasParams hL (by decide)).2.2.2
    7 (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num [fibonacciLucasParams]) (by norm_num [fibonacciLucasParams])
  by_contra he
  have hbound := h.2 (by decide) he
  norm_num [fibonacciLucasParams, lucasU] at hbound

end LucasSequenceDivisibilityNatAbsLucasUPrimeCompositeCriteria
end MathlibExtTest.NumberTheory.Recurrences
