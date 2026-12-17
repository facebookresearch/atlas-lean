/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisor
import MathlibExt.NumberTheory.ArithmeticFunction.UnitaryConvolution

/-!
# Biunitary divisors of a prime power

For a prime `p` and `0 < g`, the biunitary divisors of `p ^ g` are the powers `p ^ i` with `i ≤ g`
and `2 * i ≠ g`, so their sum is the sum of those powers (`sigmaBiunitary_prime_pow_eq_sum`).
Pairing the lower half of the exponents with the upper half shows that `p ^ (g / 2 + 1) + 1`
divides their sum (`pow_add_one_dvd_sigmaBiunitary_prime_pow`).
-/

@[expose] public section

namespace MetaMathlibExt

open Finset

/-- A prime power divisor `p ^ i` of `p ^ g` is biunitary exactly when `i` is not the middle
exponent. -/
private theorem biunitary_pow_iff {p g i : ℕ} (hp : p.Prime) (hg : 0 < g) (hi : i ≤ g) :
    gcdUnitary (p ^ i) (p ^ g / p ^ i) = 1 ↔ 2 * i ≠ g := by
  rw [Nat.pow_div hi hp.pos]
  constructor
  · intro h hmid
    have he : g - i = i := by omega
    have hmem : p ^ i ∈ (p ^ i).unitaryDivisors := by simp [Nat.unitaryDivisors_prime_pow hp]
    rw [he] at h
    have hle := le_gcdUnitary hmem hmem
    rw [h] at hle
    exact (Nat.one_lt_pow (by omega : i ≠ 0) hp.one_lt).not_ge hle
  · intro hmid
    obtain ⟨h₁, h₂⟩ := gcdUnitary_mem_unitaryDivisors
      (pow_ne_zero i hp.ne_zero) (pow_ne_zero (g - i) hp.ne_zero)
    simp only [Nat.unitaryDivisors_prime_pow hp, mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with h | h
    · exact h
    rcases h₂ with h' | h'
    · exact h'
    have he := Nat.pow_right_injective hp.two_le (h.symm.trans h')
    omega

/-- For a prime `p` and `0 < g`, the sum of the biunitary divisors of `p ^ g` is the sum of the
`p ^ i` with `i ≤ g` and `2 * i ≠ g` (all of them when `g` is odd). -/
theorem sigmaBiunitary_prime_pow_eq_sum {p g : ℕ} (hp : p.Prime) (hg : 0 < g) :
    sigmaBiunitary (p ^ g) = ∑ i ∈ range (g + 1), if 2 * i = g then 0 else p ^ i := by
  rw [sigmaBiunitary, biunitaryDivisors, sum_filter, Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  simp [biunitary_pow_iff hp hg (Nat.le_of_lt_succ (mem_range.mp hi)), ite_not]

/-- For a prime `p` and `0 < g`, `p ^ (g / 2 + 1) + 1` divides the sum of the biunitary divisors
of `p ^ g`: pair the lower block of exponents with its translate, skipping the middle exponent
when `g` is even. -/
theorem pow_add_one_dvd_sigmaBiunitary_prime_pow {p : ℕ} (hp : p.Prime) (g : ℕ) (hg : 0 < g) :
    p ^ (g / 2 + 1) + 1 ∣ sigmaBiunitary (p ^ g) := by
  let n := g / 2 + 1
  let k := (g + 1) / 2
  have hsplit : g + 1 = n + k := by dsimp [n, k]; omega
  have hblocks : n = k ∨ n = k + 1 := by dsimp [n, k]; omega
  let f (i : ℕ) := if 2 * i = g then 0 else p ^ i
  have hsum : sigmaBiunitary (p ^ g) = ∑ i ∈ range (g + 1), f i :=
    sigmaBiunitary_prime_pow_eq_sum hp hg
  have low : ∑ i ∈ range k, f i = ∑ i ∈ range k, p ^ i := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [f, show 2 * i ≠ g by omega]
  have lowBlock : ∑ i ∈ range n, f i = ∑ i ∈ range k, p ^ i := by
    rcases hblocks with h | h
    · rwa [h]
    · rw [h, sum_range_succ, low]
      simp [f, show 2 * k = g by omega]
  refine ⟨∑ i ∈ range k, p ^ i, ?_⟩
  change sigmaBiunitary (p ^ g) = (p ^ n + 1) * _
  rw [hsum, hsplit, sum_range_add, lowBlock, add_mul, one_mul, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [f, show 2 * (n + i) ≠ g by omega, pow_add]

end MetaMathlibExt
