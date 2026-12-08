/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# A power identity for the Sylvester equation

In any ring, if `A * X + X * A = Y`, then for every `k`
`(-A) ^ k * X + ∑ j ∈ range k, (-A) ^ j * Y * A ^ (k - 1 - j) = X * A ^ k`.
For matrices this expresses `X * A ^ k` through the data `A`, `Y` of the Sylvester equation.

## Main results

* `neg_pow_mul_add_sum_eq_mul_pow`: the identity, by induction on `k`.
-/

@[expose] public section

/-- If `A * X + X * A = Y` in a ring, then
`(-A) ^ k * X + ∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j) = X * A ^ k`. -/
theorem neg_pow_mul_add_sum_eq_mul_pow {R : Type*} [Ring R] {A X Y : R}
    (h : A * X + X * A = Y) (k : ℕ) :
    (-A) ^ k * X + ∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j) = X * A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkey : (-A) * X + Y = X * A := by
      rw [← h, neg_mul, ← add_assoc, neg_add_cancel, zero_add]
    suffices hsuff : (-A) ^ (k + 1) * X +
        ((∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j)) * A +
        (-A) ^ k * Y) = X * A ^ (k + 1) by
      have hsum : ∑ j ∈ Finset.range (k + 1), (-A) ^ j * Y * A ^ (k + 1 - 1 - j) =
          (∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j)) * A +
          (-A) ^ k * Y := by
        rw [show k + 1 - 1 = k from rfl]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have heq : k - j = (k - 1 - j) + 1 := by omega
        rw [heq, pow_succ]
        simp only [← mul_assoc]
      rw [hsum]; exact hsuff
    calc (-A) ^ (k + 1) * X +
        ((∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j)) * A +
        (-A) ^ k * Y)
        = (-A) ^ k * ((-A) * X + Y) +
          (∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j)) * A := by
          rw [mul_add, ← mul_assoc, ← pow_succ]
          abel
      _ = (-A) ^ k * (X * A) +
          (∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j)) * A := by
          rw [hkey]
      _ = ((-A) ^ k * X + ∑ j ∈ Finset.range k, (-A) ^ j * Y * A ^ (k - 1 - j)) * A := by
          rw [add_mul, mul_assoc]
      _ = (X * A ^ k) * A := by rw [ih]
      _ = X * A ^ (k + 1) := by rw [mul_assoc, pow_succ]
