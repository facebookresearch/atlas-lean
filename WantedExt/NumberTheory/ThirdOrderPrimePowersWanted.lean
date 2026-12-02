/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Tactic.NormNum
public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.LeonardoInfiniteNotSumOfTwoPrimePowers
public import MathlibExt.NumberTheory.PadovanInfiniteNotSumOfTwoPrimePowers
public import MathlibExt.NumberTheory.PadovanSequence
public import MathlibExt.NumberTheory.PerrinInfiniteNotSumOfTwoPrimePowers
public import MathlibExt.NumberTheory.PerrinSequence
public import MathlibExt.NumberTheory.ThirdOrderPrimePowers
public import MathlibExt.NumberTheory.TribonacciSequenceWithInitialValues001
public import WantedExt.NumberTheory.GenLeonardoWanted

namespace MetaMathlibExt

@[expose] public section

/-- Infinitely many Van der Laan numbers are not a sum of two prime powers; in fact
`V_k` is not one for every sufficiently large `k ≡ 45752 (mod 967206240)`. The paper
defines `V_0 = 1`, `V_1 = 0`, `V_2 = 1`, `V_k = V_{k-2} + V_{k-3}`, which is exactly the
repository's `shiftedPadovanSequence`.

Source: Baczkowski and Keener, *Third-Order Recurrence Sequences with
Infinitely Many Terms not Equal to the Sum of Two Prime Powers*, Journal
of Integer Sequences 29 (2026), Article 26.2.3, Theorem 4
(`jis-2026-26.2.3-thm-4`). -/
public theorem_wanted vanDerLaan_not_isSumOfTwoPrimePowers_of_modEq :
    Set.Infinite {k : ℕ | ¬ IsSumOfTwoPrimePowers (shiftedPadovanSequence k : ℤ)} ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → k ≡ 45752 [MOD 967206240] →
        ¬ IsSumOfTwoPrimePowers (shiftedPadovanSequence k : ℤ)

/-- Infinitely many Narayana's cows numbers (NC numbers) are not a sum of two prime powers;
in fact `N_k` is not one for every sufficiently large `k ≡ 137042 (mod 718391520)`. The paper
defines `N_0 = 0`, `N_1 = N_2 = 1`, `N_k = N_{k-1} + N_{k-3}`, which is the repository's
`narayanaCowsSequence`.

Source: Baczkowski and Keener, *Third-Order Recurrence Sequences with
Infinitely Many Terms not Equal to the Sum of Two Prime Powers*, Journal
of Integer Sequences 29 (2026), Article 26.2.3, Theorem 7
(`jis-2026-26.2.3-thm-7`). -/
public theorem_wanted narayanaCows_not_isSumOfTwoPrimePowers_of_modEq :
    Set.Infinite {k : ℕ | ¬ IsSumOfTwoPrimePowers (narayanaCowsSequence k : ℤ)} ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → k ≡ 137042 [MOD 718391520] →
        ¬ IsSumOfTwoPrimePowers (narayanaCowsSequence k : ℤ)

end

end MetaMathlibExt
