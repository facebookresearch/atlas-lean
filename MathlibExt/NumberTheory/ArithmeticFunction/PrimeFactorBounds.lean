/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! # Bounds from a lower cutoff on prime divisors -/

namespace ArithmeticFunction

/-- If `y` is nonnegative and every prime divisor of a nonzero natural number `n` is at least `y`,
then `y ^ cardFactors n ≤ n`, with prime factors counted with multiplicity.

The proof is adapted from the Formal-Math repository's formalization of A. Granville, D. Koukoulopoulos,
and K. Matomäki, *When the sieve works* (2012), arXiv:1205.0413. -/
public theorem pow_cardFactors_le_of_le_prime_dvd {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → y ≤ (p : ℝ)) : y ^ cardFactors n ≤ (n : ℝ) := by
  have hfactor : ∀ p ∈ n.primeFactorsList, y ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactorsList hn).mp hp
    exact h p hprime hdvd
  simpa only [List.map_const', List.prod_replicate, ← Nat.cast_list_prod,
    Nat.prod_primeFactorsList hn, cardFactors_apply] using
    List.prod_map_le_prod_map₀ (s := n.primeFactorsList) (fun _ => y) (fun p => (p : ℝ))
      (fun _ _ => hy) hfactor

end ArithmeticFunction
