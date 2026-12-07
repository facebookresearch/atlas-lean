/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed largest prime factors of consecutive natural numbers

We refute the claim that every ordered pair of distinct primes occurs as the largest prime
factors of `n` and `n + 1` for some natural number `n`. The pair `(2, 7)` cannot occur:
if `n` has largest prime factor `2` then it is a power of `2`, and such powers have residues
`1`, `2`, or `4` modulo `7`, so `n + 1` cannot have `7` as a prime factor. The supremum of the
empty prime-factor set is `0`.

The same claim for all sufficiently large distinct primes, the weakest amendment discussed on the
problem page, is refuted by Tong's quadratic-reciprocity argument. For a prime `p`, take a prime
`q ≡ -1 (mod 4 · p!)` above `p`, which exists by Dirichlet's theorem. Then `q ≡ 7 (mod 8)`, so
`2` is a square modulo `q`. Every odd prime `ℓ ≤ p` has `q ≡ -1 (mod ℓ)`, so quadratic reciprocity
(with `q ≡ 3 (mod 4)`) makes `ℓ` a square modulo `q`. If `P(n) = p` then every prime factor of `n`
is a square modulo `q`, hence so is `n`, while `-1` is not a square modulo `q ≡ 3 (mod 4)`; so
`q ∤ n + 1` and `P(n + 1) ≠ q`.

## References

* T. F. Bloom, *Erdős Problems*, Problem #649, https://www.erdosproblems.com/649,
  for the counterexample `(2, 7)`.
* A. Tong, the quadratic-reciprocity argument recorded on the same page, for the large-primes
  form.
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

/-- Erdős Problem 649 with the weakest amendment discussed on the problem page: for all sufficiently
large distinct primes `p, q` there is a natural number `n` with `P(n) = p` and `P(n + 1) = q`. -/
def consecutiveLargestPrimeFactorsLargePrimes : Prop :=
  ∃ N : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → N ≤ p → N ≤ q → p ≠ q →
    ∃ n : ℕ, n.primeFactors.sup id = p ∧ (n + 1).primeFactors.sup id = q

/-- If `2 ≤ p` and `q > p` is a prime with `q ≡ -1 (mod 4 · p!)`, then every prime `ℓ ≤ p` is a
square modulo `q`. -/
theorem isSquare_natCast_prime_of_dvd (p q : ℕ) [hq : Fact q.Prime] (hp : 2 ≤ p) (hpq : p < q)
    (hdvd : 4 * p.factorial ∣ q + 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≤ p) :
    IsSquare (ℓ : ZMod q) := by
  have h4 : 4 ∣ q + 1 := (dvd_mul_right 4 _).trans hdvd
  have h8 : 8 ∣ q + 1 := by
    have h2 : 2 ∣ p.factorial := Nat.dvd_factorial (by norm_num) hp
    have : 4 * 2 ∣ 4 * p.factorial := Nat.mul_dvd_mul_left 4 h2
    exact this.trans hdvd
  have hq3 : q % 4 = 3 := by omega
  have hq7 : q % 8 = 7 := by omega
  have hq2 : q ≠ 2 := by omega
  by_cases h2 : ℓ = 2
  · subst h2
    exact (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inr hq7)
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have hodd : ℓ % 2 = 1 := (hℓ.eq_two_or_odd).resolve_left h2
    have hneg : (q : ZMod ℓ) = -1 := by
      have hdℓ : ℓ ∣ q + 1 :=
        ((Nat.dvd_factorial hℓ.pos hℓp).trans (dvd_mul_left _ 4)).trans hdvd
      have : ((q + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdℓ
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    have hne : ℓ ≠ q := by omega
    by_cases h1 : ℓ % 4 = 1
    · have hsq : IsSquare (q : ZMod ℓ) := by
        rw [hneg]
        exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
      exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h1 hq2).1 hsq
    · have h3 : ℓ % 4 = 3 := by omega
      have hnsq : ¬ IsSquare (q : ZMod ℓ) := by
        rw [hneg]
        intro h
        exact (ZMod.exists_sq_eq_neg_one_iff.1 h) h3
      have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h3 hq3 hne
      by_contra hcon
      exact hnsq (hiff.2 hcon)

/-- If every prime `ℓ ≤ p` is a square modulo a prime `q ≡ 3 (mod 4)`, then `q ∤ n + 1` for every
`n` with `P(n) = p`, where `P(n)` is `n.primeFactors.sup id`. -/
theorem not_dvd_succ_of_forall_prime_isSquare (p q : ℕ) [hq : Fact q.Prime] (hq3 : q % 4 = 3)
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ p → IsSquare (ℓ : ZMod q)) (n : ℕ)
    (hn : n.primeFactors.sup id = p) : ¬ q ∣ n + 1 := by
  intro hdvd
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h1 : q ∣ 1 := by simpa using hdvd
    exact hq.out.one_lt.ne' (Nat.dvd_one.1 h1)
  have key : ∀ m : ℕ, m ≠ 0 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → IsSquare (ℓ : ZMod q)) →
      IsSquare (m : ZMod q) := by
    intro m
    induction m using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one => intro _ _; simp
    | prime r hr => intro _ h; exact h r hr dvd_rfl
    | mul a b iha ihb =>
      intro hab h
      have ha : a ≠ 0 := left_ne_zero_of_mul hab
      have hb : b ≠ 0 := right_ne_zero_of_mul hab
      push_cast
      exact (iha ha fun ℓ hℓ hd => h ℓ hℓ (hd.mul_right b)).mul
        (ihb hb fun ℓ hℓ hd => h ℓ hℓ (hd.mul_left a))
  have hsqn : IsSquare (n : ZMod q) := by
    refine key n hn0 fun ℓ hℓ hd => hsq ℓ hℓ ?_
    have : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hℓ, hd, hn0⟩
    rw [← hn]
    exact Finset.le_sup (f := id) this
  have hneg : (n : ZMod q) = -1 := by
    have : ((n + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  rw [hneg] at hsqn
  exact (ZMod.exists_sq_eq_neg_one_iff.1 hsqn) hq3

/--
Resolved false: the claim fails for large primes, so the weakest amendment on the problem page
fails and so does every stronger form. Proof, following A. Tong's quadratic-reciprocity argument
recorded on erdosproblems.com/649: given `N`, take a prime `p ≥ max N 2` and, by Dirichlet's
theorem, a prime `q > p` with `q ≡ -1 (mod 4 · p!)`. Every prime `ℓ ≤ p` is a square modulo `q`
(`isSquare_natCast_prime_of_dvd`), hence so is every `n` with `P(n) = p`, while `-1` is not a square
modulo `q ≡ 3 (mod 4)`; so `q ∤ n + 1`, contradicting `P(n + 1) = q`
(`not_dvd_succ_of_forall_prime_isSquare`). The distinct pair `(p, q)` has both entries at least `N`.
Source: T. F. Bloom, Erdős Problems, Problem #649, https://www.erdosproblems.com/649 (status
DISPROVED (LEAN)); resolution: the obstruction `2^k ≢ -1 (mod 7)` and A. Tong's argument recorded on
the page: for every prime `p` there are infinitely many primes `q` (any prime `q ≡ -1 (mod 4m)`,
`m` the product of the primes `≤ p`) such that no `n` has `P(n) = p` and `P(n + 1) = q`.
-/
theorem consecutiveLargestPrimeFactorsLargePrimes_refuted :
    ¬ consecutiveLargestPrimeFactorsLargePrimes := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hp2 : 2 ≤ p := le_of_max_le_right hpN
  have hNp : N ≤ p := le_of_max_le_left hpN
  have : NeZero (4 * p.factorial) := ⟨by positivity⟩
  obtain ⟨q, hqp, hq, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * p.factorial) (a := -1)
      (isUnit_one.neg) p
  have hdvd : 4 * p.factorial ∣ q + 1 := by
    have : ((q + 1 : ℕ) : ZMod (4 * p.factorial)) = 0 := by
      push_cast
      rw [hqmod]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨n, hn, hn'⟩ := hN p q hp hq hNp (by omega) (by omega)
  have hq3 : q % 4 = 3 := by
    have : 4 ∣ q + 1 := (dvd_mul_right 4 _).trans hdvd
    omega
  refine not_dvd_succ_of_forall_prime_isSquare p q hq3
    (fun ℓ hℓ hℓp => isSquare_natCast_prime_of_dvd p q hp2 hqp hdvd ℓ hℓ hℓp) n hn ?_
  have hne : (n + 1).primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hn'
    simp at hn'
    exact hq.ne_zero hn'.symm
  obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hn'] at hsup
  have : r = q := hsup.symm
  subst this
  exact (Nat.mem_primeFactors.1 hr).2.1

end MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649Wanted
