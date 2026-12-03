/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableRecurrence
import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableFirstPrimes
import MathlibExt.NumberTheory.CountingAppearancesProgressionsFirstPrimes

/-!
# Determinant recurrence for the first primes

The recurrence for available counts gives the determinant recurrence after replacing both counts
by their determinant formulas. Those formulas have independent proofs, so the argument does not
require assuming the determinant recurrence.

## References

* Florian Pausinger, *Counting Appearances of Integers in Sets of Arithmetic Progressions*,
  INTEGERS **26** (2026), Article A50, Lemma 2.
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

/-- **Lemma 2, determinant recurrence.** Let $p_1 < p_2 < \cdots$ be the primes in increasing
order. For $m \ge 0$ let $a_m$ be the determinant of the $m \times m$ integer matrix with
$p_1, \dots, p_m$ on the diagonal and $1$ in every other entry, and let $f_m = (-1)^m \det B_m$,
where $B_m$ is the $(m+1) \times (m+1)$ integer matrix whose first row consists of ones and
whose row $i + 1$, for $1 \le i \le m$, has $p_i$ in column $i$ and $1$ in every other column.
Then for every $k \ge 2$, $a_k = f_{k-1} + (p_k - 1) \cdot a_{k-1}$.

Source: Florian Pausinger, "Counting Appearances of Integers in
Sets of Arithmetic Progressions", Lemma 2. -/
public theorem onesDiagDet_firstPrimes_recurrence (k : ℕ)
    (hk : 2 ≤ k) :
    onesDiagDet (firstPrimes k) =
      borderedOnesDiagDet (firstPrimes (k - 1)) +
        ((Nat.nth Nat.Prime (k - 1) : ℤ) - 1) *
          onesDiagDet (firstPrimes (k - 1)) := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [Nat.succ_sub_one]
    have hp : (Nat.nth Nat.Prime j).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    let r : Fin (j + 1) → ℕ := fun _ => 0
    have hc := congrArg (fun a : ℕ => (a : ℤ))
      (availableCount_firstPrimes_succ j (by omega) r)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      availableCount_firstPrimes, freeCount_firstPrimes] at hc
    exact hc.trans (add_comm _ _)

end MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted
