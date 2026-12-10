/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.NumberTheory.ArithmeticDerivative
public import MathlibExt.NumberTheory.Collatz
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# The arithmetic derivative, the accelerated Collatz map and compatible semiprimes

Every positive solution `n` of the arithmetic differential equation `D(C(n)) = C(D(n))` is odd and
composite, where `D` is the arithmetic derivative and `C` the accelerated Collatz map. For
compatible semiprimes, the equations for the sums and products of the prime factors determine their
residues modulo three up to the order of each pair. The factors of the first semiprime have
opposite odd residues modulo four. A semiprime solution `pq` with `q < p` satisfies the prime gap
bound `p - q ≥ 2 √(30 p² + 2) - 10 p`; its proof uses `D(m)² ≥ 4m` for composite `m`.
For every positive solution `n` and prime `p`, `n ≠ p²`; if `p + 2`, `p + 4`, or `2p + 1`
is prime, `n` cannot be the product of `p` with that prime.

## References

* Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
  Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
  pp. 1–21, Sections 2–3, in particular Propositions 2, 3 and 5 and Corollary 6.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Bradshaw/bradshaw3.html>
* E. J. Barbeau, *Remarks on an Arithmetic Derivative*, Canadian Mathematical Bulletin
  4 (1961), pp. 117–122, Section 2(b), for the lower bound underlying Bradshaw's Lemma 1.
* Niklas Dahl, Jonas Olsson, and Alexander Loiko, *Investigations on the Properties of the
  Arithmetic Derivative*, arXiv:1108.4762 (2011), Theorem 2.1.2, also cited in Bradshaw's Lemma 1.

The proof of Corollary 6 shares the intermediate estimate from the proof of
`prime_gap_bound_of_arithmeticDerivative_collatz_comm` in this module.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The accelerated Collatz map.** The accelerated Collatz map $C : \mathbb{N} \to \mathbb{N}$
sends a natural number $n$ to $n/2$ if $n$ is even and to $(3n + 1)/2$ if $n$ is odd.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8, Section 2. -/
def collatzAccelerated (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- **The accelerated Collatz map on odd numbers.** Let $C$ be the accelerated Collatz map and
$T$ the Collatz map. For every odd natural number $n$, $C(n) = T(T(n))$.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8, Section 2. -/
theorem collatzAccelerated_of_odd {n : ℕ} (hn : n % 2 = 1) :
    collatzAccelerated n = Nat.collatzStep (Nat.collatzStep n) := by
  have h : (3 * n + 1) % 2 = 0 := by omega
  simp [collatzAccelerated, Nat.collatzStep, hn, h]

/-- **The accelerated Collatz map on even numbers.** Let $C$ be the accelerated Collatz map and
$T$ the Collatz map. For every even natural number $n$, $C(n) = T(n)$.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8, Section 2. -/
theorem collatzAccelerated_of_even {n : ℕ} (hn : n % 2 = 0) :
    collatzAccelerated n = Nat.collatzStep n := by
  simp [collatzAccelerated, Nat.collatzStep, hn]

/-- **Positive solutions of the Collatz arithmetic differential equation are odd.** Let $D$ be
the arithmetic derivative and $C$ the accelerated Collatz map. Every positive integer $n$ with
$D(C(n)) = C(D(n))$ is odd.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
Proposition 2 (`jis-2025-25.1.8-prop-2`). -/
theorem odd_of_arithmeticDerivative_collatz_comm (n : ℕ) (hn : 0 < n)
    (h : arithmeticDerivative (collatzAccelerated n) =
      collatzAccelerated (arithmeticDerivative n)) :
    Odd n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- For `n = 2m`, `C(n) = m` and the Leibniz rule gives `D(n) = m + 2 D(m)`, so the equation
    -- reads `D(m) = C(m + 2 D(m))`. If `m` is even, this says `D(m) = m / 2 + D(m)`, so `m = 0`;
    -- if `m` is odd, the right side `(3m + 6 D(m) + 1) / 2` exceeds `D(m)`.
    exfalso
    have hC : collatzAccelerated (2 * m) = m := by
      unfold collatzAccelerated
      split_ifs <;> omega
    rw [hC, arithmeticDerivative_mul, arithmeticDerivative_prime Nat.prime_two, one_mul] at h
    unfold collatzAccelerated at h
    split_ifs at h <;> omega
  · exact odd_two_mul_add_one m

/-- Every natural number $m \ge 2$ factors as $m = ab$ with $a$ prime and $b > 0$, and then
$D(m) = b + a D(b)$ by the Leibniz rule. -/
private theorem exists_prime_mul_arithmeticDerivative {m : ℕ} (hm : 2 ≤ m) :
    ∃ a b, a.Prime ∧ 0 < b ∧ m = a * b ∧
      arithmeticDerivative m = b + a * arithmeticDerivative b := by
  obtain ⟨a, ha, b, rfl⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  refine ⟨a, b, ha, Nat.pos_of_mul_pos_left (by omega : 0 < a * b), rfl, ?_⟩
  rw [arithmeticDerivative_mul, arithmeticDerivative_prime ha, one_mul]

/-- **Positive solutions of the Collatz arithmetic differential equation are composite.** Let
$D$ be the arithmetic derivative and $C$ the accelerated Collatz map. Every positive integer $n$
with $D(C(n)) = C(D(n))$ is composite, that is, $n > 1$ and $n$ is not prime.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
Proposition 3 (`jis-2025-25.1.8-prop-3`). -/
theorem composite_of_arithmeticDerivative_collatz_comm (n : ℕ) (hn : 0 < n)
    (h : arithmeticDerivative (collatzAccelerated n) =
      collatzAccelerated (arithmeticDerivative n)) :
    1 < n ∧ ¬ n.Prime := by
  have hn₁ : n ≠ 1 := by
    rintro rfl
    rw [show collatzAccelerated 1 = 2 from rfl, arithmeticDerivative_prime Nat.prime_two,
      arithmeticDerivative_one] at h
    exact (by decide : 1 ≠ collatzAccelerated 0) h
  refine ⟨by omega, fun hp => ?_⟩
  rw [arithmeticDerivative_prime hp, show collatzAccelerated 1 = 2 from rfl] at h
  -- If D(p * k) = 2 for a prime p, the product rule forces k ≤ 2.
  generalize collatzAccelerated n = m at h
  have hm : 2 ≤ m := by
    by_contra hlt
    interval_cases m <;> simp [arithmeticDerivative_zero, arithmeticDerivative_one] at h
  obtain ⟨p, k, hprime, hk0, rfl, hD⟩ := exists_prime_mul_arithmeticDerivative hm
  rw [hD] at h
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl <;>
    simp [arithmeticDerivative_one, arithmeticDerivative_prime Nat.prime_two, hprime.ne_zero] at h

/-- **Compatible semiprimes.** Natural numbers $p, q, r, s$ form a compatible semiprime pair,
and the semiprimes $pq$ and $rs$ are called compatible, when $p, q, r, s$ are primes with
$2(r + s) = p + q$ and $2rs = 3pq + 1$; equivalently, $r$ and $s$ are the roots of
$2x^2 - (p + q)x + 3pq + 1 = 0$.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8, Section 3,
definition after Proposition 7. -/
def IsCompatibleSemiprimePair (p q r s : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 * (r + s) = p + q ∧ 2 * (r * s) = 3 * (p * q) + 1

/-- **An example of compatible semiprimes.** The semiprimes $71 \cdot 1609 = 114239$ and
$349 \cdot 491$ are compatible.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8, Table 1. -/
theorem isCompatibleSemiprimePair_71_1609 : IsCompatibleSemiprimePair 71 1609 349 491 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Compatible semiprimes modulo 3.** Let $p, q, r, s$ be primes with $2(r + s) = p + q$ and
$2rs = 3pq + 1$, so that the semiprimes $pq$ and $rs$ are compatible. Then
$pq \equiv rs \equiv 2 \pmod 3$; moreover one of $p, q$ is congruent to $1$ and the other to $2$
modulo $3$, and likewise one of $r, s$ is congruent to $1$ and the other to $2$ modulo $3$.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
Proposition 8 (`jis-2025-25.1.8-prop-8`). -/
theorem IsCompatibleSemiprimePair.mod_three {p q r s : ℕ}
    (h : IsCompatibleSemiprimePair p q r s) :
    p * q % 3 = 2 ∧ r * s % 3 = 2 ∧
      ((p % 3 = 1 ∧ q % 3 = 2) ∨ (p % 3 = 2 ∧ q % 3 = 1)) ∧
      ((r % 3 = 1 ∧ s % 3 = 2) ∨ (r % 3 = 2 ∧ s % 3 = 1)) := by
  obtain ⟨hp, hq, hr, hs, hsum, hprod⟩ := h
  have hrs : r * s % 3 = 2 := by omega
  have hrs' : (r % 3 = 1 ∧ s % 3 = 2) ∨ (r % 3 = 2 ∧ s % 3 = 1) := by
    have residues (n : ℕ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rw [Nat.mul_mod] at hrs
    rcases residues r with h₁ | h₁ | h₁ <;> rcases residues s with h₂ | h₂ | h₂ <;>
      simp [h₁, h₂] at hrs ⊢
  have hsum₃ : (p + q) % 3 = 0 := by rcases hrs' with h | h <;> omega
  -- If both residues vanish, primality forces p = q = 3, whereas r + s ≥ 4.
  have hp₃ : p % 3 ≠ 0 := by
    intro hzero
    have hp_eq : p = 3 := (hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hzero)
    have hq_eq : q = 3 := (hq.dvd_iff_eq (by decide)).mp (by omega)
    have := hr.two_le
    have := hs.two_le
    omega
  have hpq : (p % 3 = 1 ∧ q % 3 = 2) ∨ (p % 3 = 2 ∧ q % 3 = 1) := by omega
  refine ⟨?_, hrs, hpq, hrs'⟩
  rw [Nat.mul_mod]
  rcases hpq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]

/-- **Compatible semiprimes modulo 4.** Let $p, q, r, s$ be primes with $2(r + s) = p + q$ and
$2rs = 3pq + 1$, so that the semiprime $pq$ is compatible with the semiprime $rs$. Then
$pq \equiv 3 \pmod 4$, and one of $p, q$ is congruent to $1$ and the other to $3$ modulo $4$.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
Proposition 10 (`jis-2025-25.1.8-prop-10`). -/
theorem IsCompatibleSemiprimePair.mod_four {p q r s : ℕ}
    (h : IsCompatibleSemiprimePair p q r s) :
    p * q % 4 = 3 ∧ ((p % 4 = 1 ∧ q % 4 = 3) ∨ (p % 4 = 3 ∧ q % 4 = 1)) := by
  obtain ⟨hp, hq, hr, hs, hsum, hprod⟩ := h
  -- If either r or s were two, the compatibility equations would give p * q < p + q.
  have hpq : p + q ≤ p * q := Nat.add_le_mul hp.two_le hq.two_le
  obtain rfl | hr_odd := hr.eq_two_or_odd
  · omega
  obtain rfl | hs_odd := hs.eq_two_or_odd
  · omega
  have hrs : r * s % 2 = 1 := by rw [Nat.mul_mod, hr_odd, hs_odd]
  have hmod : p * q % 4 = 3 := by omega
  refine ⟨hmod, ?_⟩
  obtain rfl | hp_odd := hp.eq_two_or_odd
  · omega
  -- Since r and s are odd, the sum equation makes p + q a multiple of four.
  omega

/-- The arithmetic derivative of every natural number $b \ge 2$ is positive. -/
private theorem one_le_arithmeticDerivative_of_two_le {b : ℕ} (hb : 2 ≤ b) :
    1 ≤ arithmeticDerivative b := by
  obtain ⟨a, c, -, hc0, -, hD⟩ := exists_prime_mul_arithmeticDerivative hb
  omega

/-- For a composite number $m$, the arithmetic derivative satisfies $4m \le D(m)^2$: writing
$m = ab$ with $a$ prime and $b \ge 2$ gives $D(m) = b + a D(b) \ge a + b$. -/
private theorem four_mul_le_arithmeticDerivative_sq {m : ℕ} (hm : 2 ≤ m) (hmp : ¬ m.Prime) :
    4 * m ≤ arithmeticDerivative m ^ 2 := by
  obtain ⟨a, b, ha, hb0, hb, hDm⟩ := exists_prime_mul_arithmeticDerivative hm
  have hb2 : 2 ≤ b := by
    by_contra hlt
    interval_cases b
    rw [mul_one] at hb
    exact hmp (hb ▸ ha)
  have hDb := one_le_arithmeticDerivative_of_two_le hb2
  have hD : a + b ≤ arithmeticDerivative m := by nlinarith [ha.two_le]
  have hsq : (a + b) ^ 2 ≤ arithmeticDerivative m ^ 2 := Nat.pow_le_pow_left hD 2
  have hamgm : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  omega

/-- If $p$ and $q$ are primes and $D(C(pq)) = C(D(pq))$, then $8(3pq + 1) \le (q + p)^2$.
This intermediate estimate from the proof of Proposition 5 also holds when $p = q$. -/
private theorem semiprime_collatz_comm_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : 0 < p * q)
    (h : arithmeticDerivative (collatzAccelerated (p * q)) =
      collatzAccelerated (arithmeticDerivative (p * q))) :
    8 * (3 * (p * q) + 1) ≤ (q + p) ^ 2 := by
  -- The solution `pq` is odd, so `p` and `q` are odd primes, `D(pq) = p + q` is even, and the
  -- equation reads `D(m) = (p + q) / 2` for `m = C(pq) = (3pq + 1) / 2`.
  have hodd := odd_of_arithmeticDerivative_collatz_comm _ hn h
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hodd).1
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hodd).2
  have hpq : p * q % 2 = 1 := Nat.odd_iff.mp hodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpq9 : 9 ≤ p * q := Nat.mul_le_mul hp3 hq3
  rw [arithmeticDerivative_mul, arithmeticDerivative_prime hp, arithmeticDerivative_prime hq,
    one_mul, mul_one] at h
  have hC₁ : collatzAccelerated (p * q) = (3 * (p * q) + 1) / 2 := by
    simp [collatzAccelerated, hpq]
  have hC₂ : collatzAccelerated (q + p) = (q + p) / 2 := by
    have hev : (q + p) % 2 = 0 := by omega
    simp [collatzAccelerated, hev]
  rw [hC₁, hC₂] at h
  -- `m` is composite: if it were prime, `D(m) = 1` would force `p + q < 4`.
  have hm2 : 2 ≤ (3 * (p * q) + 1) / 2 := by omega
  have hmp : ¬ ((3 * (p * q) + 1) / 2).Prime := fun hmp => by
    rw [arithmeticDerivative_prime hmp] at h
    omega
  have key := four_mul_le_arithmeticDerivative_sq hm2 hmp
  rw [h] at key
  -- Clear the two exact divisions by two.
  obtain ⟨k, hk⟩ : ∃ k, q + p = 2 * k := ⟨(q + p) / 2, by omega⟩
  have hm' : 2 * ((3 * (p * q) + 1) / 2) = 3 * (p * q) + 1 := by omega
  rw [hk, Nat.mul_div_cancel_left _ two_pos] at key
  rw [hk]
  nlinarith

/-- **Prime gap bound for semiprime solutions.** Let $D$ be the arithmetic derivative and let $C$
be the accelerated Collatz map, $C(n) = n/2$ for even $n$ and $C(n) = (3n + 1)/2$ for odd $n$.
If $p$ and $q$ are primes with $q < p$ and $D(C(pq)) = C(D(pq))$, then
$p - q \ge 2\sqrt{30p^2 + 2} - 10p$.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
Proposition 5 (`jis-2025-25.1.8-prop-5`). -/
theorem prime_gap_bound_of_arithmeticDerivative_collatz_comm (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (h : arithmeticDerivative (collatzAccelerated (p * q)) =
      collatzAccelerated (arithmeticDerivative (p * q))) :
    2 * Real.sqrt (30 * (p : ℝ) ^ 2 + 2) - 10 * p ≤ (p : ℝ) - q := by
  have hkey := semiprime_collatz_comm_bound hp hq (Nat.mul_pos hp.pos hq.pos) h
  have hR : 8 * (3 * ((p : ℝ) * q) + 1) ≤ ((q : ℝ) + p) ^ 2 := by exact_mod_cast hkey
  have hqpR : (q : ℝ) < p := by exact_mod_cast hqp
  have hA : (0 : ℝ) ≤ 30 * (p : ℝ) ^ 2 + 2 := by positivity
  have hs := Real.sq_sqrt hA
  have hs0 := Real.sqrt_nonneg (30 * (p : ℝ) ^ 2 + 2)
  -- With `B = x + 10p ≥ 0`, the inequality says `B² ≥ 4 (30p² + 2)`, so `B ≥ 2 √(30p² + 2)`.
  have hB : 4 * (30 * (p : ℝ) ^ 2 + 2) ≤ ((p : ℝ) - q + 10 * p) ^ 2 := by nlinarith
  nlinarith

/-- **No special semiprime solves the derivative–Collatz equation.** Let $D$ be the arithmetic
derivative and let $C$ be the accelerated Collatz map, $C(n) = n/2$ for even $n$ and
$C(n) = (3n + 1)/2$ for odd $n$. Let $n$ be a positive integer with $D(C(n)) = C(D(n))$ and let
$p$ be a prime. Then $n \ne p^2$; if $p + 2$ is prime then $n \ne p(p + 2)$; if $p + 4$ is prime
then $n \ne p(p + 4)$; and if $2p + 1$ is prime then $n \ne p(2p + 1)$. Thus no such $n$ is the
square of a prime, a product of twin primes, a product of cousin primes, or the product of a
Sophie Germain prime and its safe prime.

Source: Zachary P. Bradshaw, *On a Family of Solutions to Arithmetic Differential Equations
Involving the Collatz Map*, Journal of Integer Sequences 28 (2025), Article 25.1.8,
Corollary 6 (`jis-2025-25.1.8-cor-6`). -/
theorem not_special_semiprime_of_arithmeticDerivative_collatz_comm (n : ℕ)
    (hn : 0 < n)
    (h : arithmeticDerivative (collatzAccelerated n) =
      collatzAccelerated (arithmeticDerivative n))
    (p : ℕ) (hp : p.Prime) :
    n ≠ p ^ 2 ∧ ((p + 2).Prime → n ≠ p * (p + 2)) ∧ ((p + 4).Prime → n ≠ p * (p + 4)) ∧
      ((2 * p + 1).Prime → n ≠ p * (2 * p + 1)) := by
  have hp2 := hp.two_le
  have exclude {q : ℕ} (hq : q.Prime) (hpq : p ≤ q) (hqp : q ≤ 3 * p) : n ≠ p * q := by
    rintro rfl
    have hlower := semiprime_collatz_comm_bound hp hq hn h
    -- In this range, `(p + q)² ≤ (2q)² ≤ 12pq`, contradicting the commutation bound.
    have hsquare : (q + p) ^ 2 ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmul : q * q ≤ (3 * p) * q := Nat.mul_le_mul_right q hqp
    have hupper : (q + p) ^ 2 ≤ 12 * (p * q) := by nlinarith only [hsquare, hmul]
    omega
  refine ⟨?_, fun hq => exclude hq (by omega) (by omega),
    fun hq => exclude hq (by omega) (by omega), fun hq => exclude hq (by omega) (by omega)⟩
  simpa only [pow_two] using exclude hp le_rfl (by omega)

end

end MetaMathlibExt
