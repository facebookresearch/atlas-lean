/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Dense trailing-update cost convention for Householder QR

Demmel, Math 221, Fall 2024, Lecture 7 (4 October 2024), lines 222–242, charges about four
operations per entry of the trailing rectangle. This arithmetic model does not charge for
constructing normals, explicitly forming `Q`, or rounding errors. In particular it is not an
exact count of operations executed by an implementation that skips identity updates.

Source: https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_07.txt
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.QR

/-- Four operations per trailing entry, charged once per scheduled step; `Q` is implicit. -/
def householderUpdateCost (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min (m - 1) n), 4 * (m - k) * (n - k)

private theorem partial_charge (m n t : ℕ) (hm : t ≤ m) (hn : t ≤ n) :
    3 * (∑ k ∈ Finset.range t, 4 * (m - k) * (n - k) : ℕ) =
      (12 * (m : ℤ) * n * t - 6 * (m + (n : ℤ)) * t * (t - (1 : ℤ)) +
        2 * t * (t - (1 : ℤ)) * (2 * t - (1 : ℤ))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega) (by omega)]
    push_cast [Nat.cast_sub (by omega : t ≤ m), Nat.cast_sub (by omega : t ≤ n)]
    ring

/-- Three times the dense update charge has cubic part `6mn² - 2n³`. The remaining terms are
lower order, and the last `1 × 1` update is omitted precisely for a nonempty square matrix.
Dividing the cubic part by three gives the familiar leading cost `2mn² - ⅔n³`. -/
theorem three_mul_householderUpdateCost {m n : ℕ} (hmn : n ≤ m) :
    3 * (householderUpdateCost m n : ℤ) =
      6 * (m : ℤ) * n ^ 2 - 2 * (n : ℤ) ^ 3 + 6 * m * n + 2 * n -
        (if m = n ∧ 0 < n then 12 else 0) := by
  have h := partial_charge m n (min (m - 1) n) (by omega) (by omega)
  unfold householderUpdateCost
  rw [h]
  by_cases he : m = n
  · subst m
    cases n with
    | zero => decide
    | succ n =>
      rw [show min (n + 1 - 1) (n + 1) = n by omega]
      simp only [Nat.cast_succ, true_and, Nat.zero_lt_succ, ite_true]
      ring
  · rw [show min (m - 1) n = n by omega]
    simp only [he, false_and, ite_false, sub_zero]
    ring

end MathlibExt.LinearAlgebra.Matrix.QR
