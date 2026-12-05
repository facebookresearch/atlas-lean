/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MaximumNimJosephusZero

/-! # Tests for the Josephus survivor formula from the zero orbit -/

namespace MathlibExtTest.MaximumNimJosephusZero

open MetaMathlibExt

-- Identify the existential witness by testing its predecessor and its value.
private theorem survivorAtCrossing (k n p : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hprev : Nat.iterate (maximumNimH k) (p - 1) 0 < n * (k - 1))
    (hcross : n * (k - 1) ≤ Nat.iterate (maximumNimH k) p 0) :
    josephus k n = n * k - Nat.iterate (maximumNimH k) p 0 := by
  obtain ⟨q, hq, hqprev, hqcross, hj⟩ := josephus_eq_mul_sub_iterate_maximumNimH_zero k n hk hn
  have mono : Monotone (fun i => Nat.iterate (maximumNimH k) i 0) :=
    monotone_nat_of_le_succ fun i => by
      rw [Function.iterate_succ_apply']
      exact (Nat.le_succ _).trans (maximumNimH_succ_le k _ hk).2
  have heq : p = q := by
    apply Nat.le_antisymm
    · by_contra! h
      exact (not_lt_of_ge (hqcross.trans (mono (show q ≤ p - 1 by omega)))) hprev
    · by_contra! h
      exact (not_lt_of_ge (hcross.trans (mono (show p ≤ q - 1 by omega)))) hqprev
  simpa only [heq] using hj

-- The smallest admissible instance crosses at the very first step.
example : josephus 2 1 = 1 := by
  calc
    josephus 2 1 = 1 * 2 - Nat.iterate (maximumNimH 2) 1 0 :=
      survivorAtCrossing 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    _ = 1 := by decide

-- From n = 2 to n = 3, the same iterate (3) crosses both thresholds;
-- the Euler update reaches the upper endpoint without wrapping to zero.
example : josephus 2 2 = 1 ∧ josephus 2 3 = 3 := by
  constructor
  · calc
      josephus 2 2 = 2 * 2 - Nat.iterate (maximumNimH 2) 2 0 :=
        survivorAtCrossing 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = 1 := by decide
  · calc
      josephus 2 3 = 3 * 2 - Nat.iterate (maximumNimH 2) 2 0 :=
        survivorAtCrossing 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = 3 := by decide

-- With k = 8, the next threshold after 7 is 14. The orbit passes through
-- 9, 11, and 13 before reaching 15; the Euler update wraps.
example :
    Nat.iterate (maximumNimH 8) 7 0 = 7 ∧ Nat.iterate (maximumNimH 8) 8 0 = 9 ∧
    Nat.iterate (maximumNimH 8) 9 0 = 11 ∧ Nat.iterate (maximumNimH 8) 10 0 = 13 ∧
    Nat.iterate (maximumNimH 8) 11 0 = 15 := by decide

example : josephus 8 2 = 1 := by
  calc
    josephus 8 2 = 2 * 8 - Nat.iterate (maximumNimH 8) 11 0 :=
      survivorAtCrossing 8 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    _ = 1 := by decide

end MathlibExtTest.MaximumNimJosephusZero
