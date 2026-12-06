/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality in the bound of a squared finite sum by the sum of squares

Mathlib's `sq_sum_le_card_mul_sum_sq` gives `(∑_{i ∈ s} f i)² ≤ #s * ∑_{i ∈ s} f i²` for a finite
set `s`. For real `f`, equality holds exactly when `f` is constant on `s`.

## Main results

* `Finset.sq_sum_eq_card_mul_sum_sq_iff`: the equality case.

## Implementation notes

The proof uses `∑_{i, j ∈ s} (f i - f j)² = 2 (#s * ∑_{i ∈ s} f i² - (∑_{i ∈ s} f i)²)`.
-/

@[expose] public section

namespace Finset

variable {ι : Type*}

-- `∑_{i, j ∈ s} (f i - f j)² = 2 (#s ∑ f² - (∑ f)²)`.
private theorem sum_sum_sub_sq (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 2 * (#s * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_mul]
  ring

/-- **Equality case of the bound on a squared finite sum.** For a finite set $s$ and real numbers
$f(i)$, $i \in s$,
$$\Big(\sum_{i \in s} f(i)\Big)^2 = |s| \sum_{i \in s} f(i)^2$$
exactly when $f(i) = f(j)$ for all $i, j \in s$.

Source: derived here: $\sum_{i, j \in s} (f(i) - f(j))^2 = 2\big(|s| \sum_{i \in s} f(i)^2 -
(\sum_{i \in s} f(i))^2\big)$, a sum of squares that vanishes exactly when $f$ is constant on
$s$. -/
theorem sq_sum_eq_card_mul_sum_sq_iff (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = #s * ∑ i ∈ s, f i ^ 2 ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  have h2 := sum_sum_sub_sq s f
  constructor
  · intro h i hi j hj
    have h0 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 := by
      rw [h2, h]
      ring
    have hi' := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ =>
      sq_nonneg (f i - f j)).1 h0 i hi
    have hij := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (f i - f j)).1 hi' j hj
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hij)
  · intro h
    have h0 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => by rw [h i hi j hj, sub_self]; ring
    linarith

end Finset
