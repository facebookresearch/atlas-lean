/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Odd divisor sums for powers of two

Every divisor of a power of two is a power of two. Only the zeroth power is odd.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  [INTEGERS 25 (2025), Article A94](https://math.colgate.edu/~integers/z94/z94.pdf),
  pp. 1–11, Corollary 10 (p. 8) uses the odd-divisor sum.
-/

namespace MetaMathlibExt

/-- **Odd-divisor sum of a power of two.** For every natural number $e$,
$\sigma_{\mathrm{odd}}(2^e) = 1$, since $1$ is the only odd divisor. -/
public theorem sigmaOdd_two_pow (e : ℕ) : sigmaOdd (2 ^ e) = 1 := by
  have h : ((2 ^ e).divisors.filter Odd : Finset ℕ) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd⟩
      obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      cases j with
      | zero => rfl
      | succ j =>
        exact ((Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero j)))).elim
    · rintro rfl
      exact ⟨⟨one_dvd _, pow_ne_zero _ (by decide)⟩, odd_one⟩
  rw [sigmaOdd, h, Finset.sum_singleton]

end MetaMathlibExt
