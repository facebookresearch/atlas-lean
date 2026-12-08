/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumHalfGoodThresholdPiZmodPrimePowLe

/-!
# Tests for half-good thresholds in prime-power products

We specialise the upper bound to one coordinate, distinct primes, repeated primes, and
an empty product.

## References

* Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in Abelian
  Groups*, INTEGERS 24 (2024), Article A93, Theorem 4.
-/

namespace MathlibExtTest.Combinatorics.Additive
namespace SmallCrossNumberZeroSumHalfGoodThresholdPiZmodPrimePowLe

open MetaMathlibExt

example : ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
    (halfGoodThreshold (Fin 1 → ZMod (3 ^ k)) : ℝ) ≤
      (k : ℝ) * Real.exp ((Real.logb 2 3 * Real.logb 2 k) ^ ((1 : ℝ) / 2) -
        (1 : ℝ) / 2 * Real.logb 2 (Real.logb 2 k) + C) := by
  have h := halfGoodThreshold_pi_zmod_prime_pow_le 1 (fun _ => 3)
  norm_num at h ⊢
  exact h

private def twoPrimes : Fin 2 → ℕ := ![2, 3]

private instance (i : Fin 2) : Fact (twoPrimes i).Prime := by
  fin_cases i
  · exact ⟨Nat.prime_two⟩
  · exact ⟨Nat.prime_three⟩

example : ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
    (halfGoodThreshold ((i : Fin 2) → ZMod (twoPrimes i ^ k)) : ℝ) ≤
      (k : ℝ) ^ 2 * Real.exp ((3 * Real.logb 2 3 * Real.logb 2 k) ^ ((1 : ℝ) / 3) -
        (2 : ℝ) / 3 * Real.logb 2 (Real.logb 2 k) + C) := by
  have h := halfGoodThreshold_pi_zmod_prime_pow_le 2 twoPrimes
  norm_num [twoPrimes, Fin.prod_univ_two, Nat.factorial,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_div_right_comm] at h ⊢
  exact h

example : ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
    (halfGoodThreshold (Fin 2 → ZMod (3 ^ k)) : ℝ) ≤
      (k : ℝ) ^ 2 * Real.exp ((3 * Real.logb 2 3 ^ 2 * Real.logb 2 k) ^ ((1 : ℝ) / 3) -
        (2 : ℝ) / 3 * Real.logb 2 (Real.logb 2 k) + C) := by
  have h := halfGoodThreshold_pi_zmod_prime_pow_le 2 (fun _ => 3)
  norm_num [Fin.prod_univ_two, Nat.factorial, mul_div_right_comm] at h ⊢
  exact h

example : ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
    (halfGoodThreshold ((i : Fin 0) → ZMod ((Fin.elim0 i : ℕ) ^ k)) : ℝ) ≤
      Real.exp (Real.logb 2 k / 2 + C) := by
  have : ∀ i : Fin 0, Fact ((Fin.elim0 i : ℕ).Prime) := fun i => i.elim0
  simpa [div_eq_mul_inv, mul_comm] using
    halfGoodThreshold_pi_zmod_prime_pow_le 0 Fin.elim0

end SmallCrossNumberZeroSumHalfGoodThresholdPiZmodPrimePowLe
end MathlibExtTest.Combinatorics.Additive
