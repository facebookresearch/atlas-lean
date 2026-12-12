/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int

/-!
# A weighted first moment of binomial coefficients

For `c ≥ 1`, `∑_{d ≤ m} d (c - 1) ^ (m - d) choose m d = m c ^ (m - 1)`: the number of pairs of a
word of length `m` over an alphabet of size `c` and a position holding a distinguished letter, or
the derivative of `(x + (c - 1)) ^ m` at `x = 1`. For `c = 2` this is Mathlib's
`Nat.sum_range_mul_choose`.

## Main results

* `Nat.sum_range_mul_pow_mul_choose`
-/

@[expose] public section

open Finset Nat

namespace Nat

/-- For `1 ≤ c`, `∑ d ∈ range (m + 1), d * (c - 1) ^ (m - d) * m.choose d = m * c ^ (m - 1)`. -/
theorem sum_range_mul_pow_mul_choose (m c : ℕ) (hc : 1 ≤ c) :
    ∑ d ∈ Finset.range (m + 1), d * (c - 1) ^ (m - d) * m.choose d = m * c ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero, add_zero]
    have hab : ∀ x ∈ Finset.range (n + 1),
        (x + 1) * (c - 1) ^ (n + 1 - (x + 1)) * (n + 1).choose (x + 1) =
        (n + 1) * ((c - 1) ^ (n - x) * n.choose x) := by
      intro x hx
      have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have h1 : n + 1 - (x + 1) = n - x := by omega
      rw [h1]
      have h2 : (x + 1) * (n + 1).choose (x + 1) = (n + 1) * n.choose x := by
        have := Nat.add_one_mul_choose_eq n x
        linarith
      calc (x + 1) * (c - 1) ^ (n - x) * (n + 1).choose (x + 1)
          = (c - 1) ^ (n - x) * ((x + 1) * (n + 1).choose (x + 1)) := by ring
        _ = (c - 1) ^ (n - x) * ((n + 1) * n.choose x) := by rw [h2]
        _ = (n + 1) * ((c - 1) ^ (n - x) * n.choose x) := by ring
    rw [Finset.sum_congr rfl hab, ← Finset.mul_sum]
    congr 1
    have hc1 : c = 1 + (c - 1) := by omega
    conv_rhs => rw [hc1]
    have h := add_pow (1 : ℕ) (c - 1) n
    simp only [one_pow, one_mul, Nat.cast_id] at h
    exact h.symm

end Nat
