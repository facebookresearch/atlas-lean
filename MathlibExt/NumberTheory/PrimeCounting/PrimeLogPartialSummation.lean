/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Partial summation for logarithmically weighted primes

The proof is adapted from the Formal-Math repository's formalization of Omkar Baraskar and Ingrid Vukusic,
*Bounds for Sets of Remainders* (2026), Journal of Integer Sequences 29, Article 26.1.4.
-/

open Finset MeasureTheory

namespace Chebyshev

/-- The sum of `log p / p` over primes `p ≤ x` satisfies
`∑_{p ≤ x} log p / p = θ(x) / x + ∫_{(1, x]} θ(t) / t ^ 2`, expressed using
Chebyshev's theta function by Abel summation. -/
public theorem sum_log_div_prime_eq_theta_div_add_integral (x : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p) =
      theta x / x + ∫ t in Set.Ioc 1 x, theta t / t ^ 2 := by
  let a : ℕ → ℝ := fun n ↦ if n.Prime then Real.log n else 0
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t :=
    fun _ ht ↦ (hasDerivAt_inv (ne_of_gt (zero_lt_one.trans_le ht.1))).differentiableAt
  have hint : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc (1 : ℝ) x) := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc ((continuousOn_id.pow 2).inv₀ ?_).neg
    exact fun _ ht ↦ pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le ht.1))
  rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  calc
    _ = ∑ n ∈ Icc 0 ⌊x⌋₊, (n : ℝ)⁻¹ * a n := by
      simp_rw [a, mul_ite, mul_zero, div_eq_inv_mul]
    _ = _ := by
      simpa only [a, div_eq_inv_mul, theta_eq_sum_Icc, sum_filter, deriv_inv, neg_mul, integral_neg,
        sub_neg_eq_add] using
        sum_mul_eq_sub_integral_mul₀ a (f := fun t ↦ t⁻¹) (by simp [a]) x hdiff hint

end Chebyshev
