/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum

/-!
# Falling-factorial moments of a row of Pascal's triangle

For all natural numbers `n` and `r`,
`∑_{k=0}^{n} C(n, k) k (k - 1) ⋯ (k - r + 1) = n (n - 1) ⋯ (n - r + 1) 2^{n - r}`,
with the falling factorials `Nat.descFactorial`. For `r = 1` this is Mathlib's
`Nat.sum_range_mul_choose`. Divided by `2 ^ n`, it says that the `r`-th factorial moment of the
binomial law with `n` trials and success probability `1 / 2` is `n (n - 1) ⋯ (n - r + 1) / 2 ^ r`.

The proof uses the trinomial revision `C(n, k) C(k, r) = C(n, r) C(n - r, k - r)`
(`Nat.choose_mul`) and the row sum `∑_i C(n - r, i) = 2^{n - r}`.

## Main results

* `Nat.sum_range_choose_mul_descFactorial`: the identity above.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed.,
  Addison-Wesley (1994), §5.1.
-/

@[expose] public section

open Finset

namespace Nat

/-- **Falling-factorial moments of a row of Pascal's triangle.** For all natural numbers `n`
and `r`, `∑_{k=0}^{n} C(n, k) k (k - 1) ⋯ (k - r + 1) = n (n - 1) ⋯ (n - r + 1) 2^{n - r}`, with
the falling factorials `Nat.descFactorial`. Both sides vanish when `n < r`. -/
theorem sum_range_choose_mul_descFactorial (n r : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * k.descFactorial r = n.descFactorial r * 2 ^ (n - r) := by
  rcases lt_or_ge n r with h | h
  · rw [descFactorial_eq_zero_iff_lt.2 h, zero_mul]
    refine sum_eq_zero fun k hk => ?_
    rw [descFactorial_eq_zero_iff_lt.2 (by rw [mem_range] at hk; omega), mul_zero]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show r + s + 1 = r + (s + 1) by omega, sum_range_add,
      sum_eq_zero fun k hk => by
        rw [descFactorial_eq_zero_iff_lt.2 (mem_range.1 hk), mul_zero],
      zero_add, Nat.add_sub_cancel_left, ← sum_range_choose s, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ s := by rw [mem_range] at hi; omega
    have key := choose_mul (n := r + s) (k := r + i) (s := r) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at key
    rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
      mul_left_comm, key]
    ring

end Nat
