/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.ModEq

/-!
# Prescribed largest prime factors of consecutive natural numbers

We refute the claim that every ordered pair of distinct primes occurs as the largest prime
factors of `n` and `n + 1` for some natural number `n`. The pair `(2, 7)` cannot occur:
if `n` has largest prime factor `2` then it is a power of `2`, and such powers have residues
`1`, `2`, or `4` modulo `7`, so `n + 1` cannot have `7` as a prime factor. The supremum of the
empty prime-factor set is `0`.

## References

* T. F. Bloom, *Erdős Problems*, Problem #649, https://www.erdosproblems.com/649,
  for the counterexample `(2, 7)`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649Wanted

/-- Erdős Problem 649 restricted to distinct primes: for any two distinct primes `p, q`
there is a natural number `n` with `P(n) = p` and `P(n + 1) = q`, where `P(m)` is the largest
prime factor of `m` (`0` if `m ≤ 1`). The source asks about any two primes; a common prime
cannot divide both `n` and `n + 1`. -/
def consecutiveLargestPrimeFactors : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∃ n : ℕ, n.primeFactors.sup id = p ∧ (n + 1).primeFactors.sup id = q

/--
Resolved false: no `n` has `P(n) = 2` and `P(n + 1) = 7`, since `n` would be a power of `2` and `2^k
≢ -1 (mod 7)`; erdosproblems.com/649 lists the problem as disproved, with a Lean proof of the
formal-conjectures statement. Source: T. F. Bloom, Erdős Problems, Problem #649,
https://www.erdosproblems.com/649 (status DISPROVED (LEAN)); resolution: erdosproblems.com/649: the
obstruction 2^k ≢ -1 (mod 7), and A. Tong's quadratic-reciprocity argument recorded on the page
(a stronger result, not proved here), for every prime p there are infinitely many primes q (any
prime q ≡ -1 mod 4m, m the product of the primes ≤ p) such that no n has P(n) = p and P(n + 1) = q,
https://www.erdosproblems.com/649.
-/
theorem consecutiveLargestPrimeFactors_refuted : ¬ consecutiveLargestPrimeFactors := by
  intro h
  obtain ⟨n, hp, hq⟩ := h 2 7 Nat.prime_two Nat.prime_seven (by decide)
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 ^ k := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
    intro r hr hrd
    have hrle : r ≤ n.primeFactors.sup id := Finset.le_sup (f := id) (hr.mem_primeFactors hrd hn)
    rw [hp] at hrle
    exact le_antisymm hrle hr.two_le
  have hs : (n + 1).primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    simp [he] at hq
  obtain ⟨q, hqmem, hqeq⟩ := (n + 1).primeFactors.exists_mem_eq_sup hs id
  have hdvd : 7 ∣ n + 1 := by
    rw [← hq, hqeq]
    exact Nat.dvd_of_mem_primeFactors hqmem
  rw [hk] at hdvd
  have hperiod : (2 : ℕ) ^ 3 ≡ 1 [MOD 7] := by decide
  have hreduce : (2 : ℕ) ^ k ≡ 2 ^ (k % 3) [MOD 7] := calc
    (2 : ℕ) ^ k ≡ (2 ^ 3) ^ (k / 3) * 2 ^ (k % 3) [MOD 7] := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 2 ^ (k % 3) [MOD 7] := by
      simpa only [one_pow, one_mul] using (hperiod.pow (k / 3)).mul_right (2 ^ (k % 3))
  have hsmall : ∀ r : Fin 3, ¬ ((2 : ℕ) ^ (r : ℕ) + 1 ≡ 0 [MOD 7]) := by decide
  exact hsmall ⟨k % 3, Nat.mod_lt _ (by decide)⟩
    ((hreduce.add_right 1).symm.trans hdvd.modEq_zero_nat)

end MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649Wanted
