/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import MathlibExt.NumberTheory.PQRFibonacciPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Second-kind (p,q)-Lucas polynomial identities

Over a field, with natural parameters $r \ge 1$, $s$, $m$ and $n$ and field elements
$x, y, p, q$ with $p \ne 0$, we express the second-kind $(p,q)$-$r$-Lucas polynomial of
type $s$ as a difference of two $(p,q)$-$r$-Fibonacci terms. The division-free binomial
coefficients allow any natural $s$, including values outside the source's range $1 \le s \le r$,
and the difference formula does not require $q \ne 0$. For $n \ge r$ and $q \ne 0$, the second
Fibonacci recurrence and weighted homogeneity give both the splitting and the recurrence-type
formulas.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Definition 1 and Theorem 2, equation (5) (p. 6), Definition 2 and Theorem 3, parts 1–3
  (p. 8). The splitting formula has $n \ge r$ and extends to every natural $s$.
  We split the sum as in the proof on pp. 9–10 and use the second recurrence with
  both variables divided by $p$. https://math.colgate.edu/~integers/z38/z38.pdf#page=8
* We use `MetaMathlibExt.pqRFibonacci_succ_eq_right` from
  `MathlibExt.NumberTheory.PQRFibonacciPolynomial`, and use the same successor expansion
  of the $q$-exponent as in that recurrence's coefficient argument.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Second-kind (p, q)-Lucas polynomials.** Let $K$ be a field, let $r$, $s$ and $m$ be natural
numbers, let $x, y, p, q \in K$, and write $[a, b]_{p,q}$ for the $(p, q)$-binomial
coefficients. The second-kind $(p, q)$-analogue $\mathbb{V}^{(r,s)}_n(x, y, p, q, m)$ of the
$r$-Lucas polynomial of type $s$, written $\mathbb{V}_n$, is defined by $\mathbb{V}_0 = s + 1$
and, for $n \ge 1$,
$$
\mathbb{V}_n = \sum_{k=0}^{\lfloor n/(r+1) \rfloor}
\frac{p^{\binom{n-(r+1)k}{2}} q^{\binom{k+1}{2} + m\binom{k}{2}}}{p^k}\,
d_{n,k}\,x^{n-(r+1)k} y^k,
$$
where $d_{n,0} = [n, 0]_{p,q}$ and, for $k \ge 1$,
$d_{n,k} = [n - rk, k]_{p,q} + s\,q^{n-(r+1)k} [n - rk - 1, k - 1]_{p,q}$. Division by $0$ is
read as $0$, so for $p = 0$ every term with $k \ge 1$ vanishes.

The paper writes $d_{n,k}$ as
$[n - rk, k]_{p,q} (1 + s\,q^{n-(r+1)k} [k]_{p,q} / [n - rk]_{p,q})$, with $[a]_{p,q}$ the
$(p, q)$-numbers; the two agree whenever $[n - rk]_{p,q} \ne 0$.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Definition 2. -/
public def pqRLucasSecond {K : Type*} [Field K] (r s : ℕ) (x y p q : K) (m : ℕ) : ℕ → K
  | 0 => (s : K) + 1
  | n + 1 => ∑ k ∈ Finset.range ((n + 1) / (r + 1) + 1),
      p ^ (n + 1 - (r + 1) * k).choose 2 * q ^ ((k + 1).choose 2 + m * k.choose 2) / p ^ k *
        (pqBinomial p q (n + 1 - r * k) k +
          if k = 0 then 0 else s * q ^ (n + 1 - (r + 1) * k) * pqBinomial p q (n - r * k) (k - 1)) *
        x ^ (n + 1 - (r + 1) * k) * y ^ k

/-- **Initial value of the second-kind (p, q)-Lucas polynomials.** Let $K$ be a field, let $r$,
$s$ and $m$ be natural numbers, and let $x, y, p, q \in K$. The second-kind $(p, q)$-analogue
$\mathbb{V}^{(r,s)}_n(x, y, p, q, m)$ of the $r$-Lucas polynomial of type $s$ satisfies
$\mathbb{V}^{(r,s)}_0(x, y, p, q, m) = s + 1$.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Definition 2. -/
public theorem pqRLucasSecond_zero {K : Type*} [Field K] (r s : ℕ) (x y p q : K) (m : ℕ) :
    pqRLucasSecond r s x y p q m 0 = (s : K) + 1 := rfl

end

-- Scaling y cancels the denominator; scaling x raises the upper index of the p-weight.
private theorem pqRLucasSecond_scaled_weight {K : Type*} [Field K] (x y p q c : K)
    (hp : p ≠ 0) (d k e : ℕ) :
    p ^ d.choose 2 * q ^ e / p ^ k * c * (p * x) ^ d * (p * y) ^ k =
      p ^ (d + 1).choose 2 * q ^ e * c * x ^ d * y ^ k := by
  have hchoose : (d + 1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right, Nat.add_comm]
  rw [hchoose, pow_add]
  simp only [mul_pow, div_eq_mul_inv]
  calc
    _ = p ^ d.choose 2 * p ^ d * q ^ e * c * x ^ d * y ^ k * ((p ^ k)⁻¹ * p ^ k) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hp), mul_one]

-- The two coefficient contributions are Fibonacci sums, with the second starting at k = 1.
private theorem pqRLucasSecond_scaled_succ {K : Type*} [Field K] (r s : ℕ) (x y p q : K)
    (hp : p ≠ 0) (m n : ℕ) :
    pqRLucasSecond r s (p * x) (p * y) p q m (n + 1) =
      pqRFibonacci r x y p q m (n + 1 + 1) +
        s * (q * y) * pqRFibonacci r (q * x) (q ^ (m + 1) * y) p q m (n + 1 - r) := by
  let d (k : ℕ) := n + 1 - (r + 1) * k
  let e (k : ℕ) := (k + 1).choose 2 + m * k.choose 2
  let tail (k : ℕ) : K := p ^ (d k + 1).choose 2 * q ^ (e k) *
    (if k = 0 then 0 else s * q ^ (d k) * pqBinomial p q (n - r * k) (k - 1)) *
    x ^ (d k) * y ^ k
  have hsplit : pqRLucasSecond r s (p * x) (p * y) p q m (n + 1) =
      pqRFibonacci r x y p q m (n + 1 + 1) +
        ∑ k ∈ Finset.range ((n + 1) / (r + 1) + 1), tail k := by
    rw [pqRLucasSecond, pqRFibonacci, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (r + 1) * k ≤ n + 1 := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos r),
        Nat.mul_comm k (r + 1)] using hk
    rw [show n + 1 + 1 - (r + 1) * k = d k + 1 by dsimp only [d]; omega,
      pqRLucasSecond_scaled_weight x y p q _ hp]
    dsimp only [tail, d, e]
    ring
  rw [hsplit]
  congr 1
  have hzero : tail 0 = 0 := by simp [tail]
  by_cases hn : r ≤ n
  · have hidx : n + 1 - r = (n - r) + 1 := by omega
    have hdiv : (n + 1) / (r + 1) = (n - r) / (r + 1) + 1 := by
      conv_lhs => rw [show n + 1 = (n - r) + (r + 1) by omega, Nat.add_div_right _ (Nat.succ_pos r)]
    rw [hdiv, Finset.sum_range_succ', hzero, add_zero, hidx, pqRFibonacci, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (r + 1) * k ≤ n - r := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos r),
        Nat.mul_comm k (r + 1)] using hk
    have hd : d (k + 1) = n - r - (r + 1) * k := by
      dsimp only [d]
      rw [Nat.mul_succ]
      omega
    have hweight : (n - r) + 1 - (r + 1) * k = n - r - (r + 1) * k + 1 := by omega
    have htop : n - r * (k + 1) = n - r - r * k := by
      rw [Nat.mul_succ]
      omega
    have he : e (k + 1) = e k + (m + 1) * k + 1 := by
      have hk : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.add_comm]
      dsimp only [e]
      rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, hk]
      ring
    simp only [tail, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hd, htop, he, hweight,
      pow_add q, pow_one, mul_pow, ← pow_mul]
    dsimp only [e]
    ring
  · rw [Nat.div_eq_of_lt (show n + 1 < r + 1 by omega), zero_add, Finset.sum_range_one,
      hzero, show n + 1 - r = 0 by omega, pqRFibonacci_zero, mul_zero]

/-- **Second-kind (p, q)-Lucas polynomials as a difference of (p, q)-Fibonacci polynomials.** Let
$K$ be a field, let $r \ge 1$, $s$ and $m$ be natural numbers, and let $x, y, p, q \in K$ with
$p \ne 0$. Write $U_n(x, y)$ for the $(p, q)$-analogue of the $r$-Fibonacci polynomial with
parameters $p, q, m$, and $\mathbb{V}_n(x, y)$ for the second-kind $(p, q)$-analogue of the
$r$-Lucas polynomial of type $s$ with the same parameters. Then for every natural number $n$,
$$
\mathbb{V}_n(x, y) = (s + 1)\,U_{n+1}(x/p, y/p) - s\,x\,U_n(x, y).
$$

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 3, part 2 (`integers-2025-A38-thm-3`). -/
public theorem pqRLucasSecond_eq_succ_mul_sub {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (s : ℕ) (x y p q : K) (hp : p ≠ 0) (m n : ℕ) :
    pqRLucasSecond r s x y p q m n
      = (s + 1) * pqRFibonacci r (x / p) (y / p) p q m (n + 1)
        - s * x * pqRFibonacci r x y p q m n := by
  cases n with
  | zero => simp [pqRLucasSecond_zero, pqRFibonacci_zero, pqRFibonacci_one]
  | succ n =>
    have hx : p * (x / p) = x := by rw [mul_comm, div_mul_cancel₀ _ hp]
    have hy : p * (y / p) = y := by rw [mul_comm, div_mul_cancel₀ _ hp]
    have hsplit := pqRLucasSecond_scaled_succ r s (x / p) (y / p) p q hp m n
    rw [hx, hy] at hsplit
    have hrec : pqRFibonacci r (x / p) (y / p) p q m (n + 1 + 1) =
        x * pqRFibonacci r x y p q m (n + 1) +
          q * (y / p) * pqRFibonacci r (q * (x / p)) (q ^ (m + 1) * (y / p)) p q m (n + 1 - r) := by
      by_cases hn : r ≤ n + 1
      · rw [pqRFibonacci_succ_eq_right hr hn, hx, hy]
      · -- Below the order, both Fibonacci sums reduce to their constant-in-y terms.
        have hshort (j : ℕ) (hj : j < r + 1) (a b : K) :
            pqRFibonacci r a b p q m (j + 1) = p ^ (j + 1).choose 2 * a ^ j := by
          rw [pqRFibonacci, Nat.div_eq_of_lt hj, zero_add, Finset.sum_range_one]
          simp [pqBinomial_zero_right]
        have hchoose : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
          rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, Nat.add_comm]
        rw [show n + 1 - r = 0 by omega, pqRFibonacci_zero, mul_zero, add_zero,
          hshort (n + 1) (by omega), hshort n (by omega), hchoose, pow_add, mul_assoc,
          ← mul_pow, hx, pow_succ x n]
        ring
    rw [hsplit, hrec]
    ring

-- In the summand of U_(n+1), x has weight 1 and y has weight r+1.
private theorem pqRFibonacci_weighted_scale {R : Type*} [CommSemiring R] (r n m : ℕ)
    (t x y p q : R) :
    pqRFibonacci r (t * x) (t ^ (r + 1) * y) p q m (n + 1) =
      t ^ n * pqRFibonacci r x y p q m (n + 1) := by
  simp only [pqRFibonacci, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : (r + 1) * k ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have he : t ^ (n - (r + 1) * k) * t ^ ((r + 1) * k) = t ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [mul_pow, mul_pow, ← pow_mul, ← he]
  ring

-- Scale the second Fibonacci recurrence to use the same shifted term in both Lucas formulas.
private theorem pqRFibonacci_div_succ_eq_add {K : Type*} [Field K] {r n : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) (x y p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    pqRFibonacci r (x / p) (y / p) p q m (n + 1) = x * pqRFibonacci r x y p q m n +
      (q / p) ^ (n - r) * y * pqRFibonacci r x (y * p ^ r * q ^ m / q ^ r) p q m (n - r) := by
  let t := q / p
  let z := y * p ^ r * q ^ m / q ^ r
  have hcancel (v : K) : p * (v / p) = v := (mul_comm _ _).trans (div_mul_cancel₀ v hp)
  have hquot (v : K) : q * (v / p) = t * v := by
    simp only [t, div_eq_mul_inv]
    ring
  have hz : q ^ (m + 1) * (y / p) = t ^ (r + 1) * z := by
    dsimp only [t, z]
    rw [div_pow, pow_succ q m, pow_succ q r, pow_succ p r]
    field_simp [hp, hq]
  have hU := pqRFibonacci_succ_eq_right hr hn (x / p) (y / p) p q m
  rw [hcancel x, hcancel y, hquot x, hquot y, hz] at hU
  have hscale : t * y * pqRFibonacci r (t * x) (t ^ (r + 1) * z) p q m (n - r) =
      t ^ (n - r) * y * pqRFibonacci r x z p q m (n - r) := by
    cases n - r with
    | zero => simp only [pqRFibonacci_zero, mul_zero]
    | succ j =>
      rw [pqRFibonacci_weighted_scale, pow_succ t j]
      ring
  rw [hscale] at hU
  exact hU

/-- **Splitting formula for second-kind (p, q)-Lucas polynomials.** Let $K$ be a field, let
$r \ge 1$, $s$ and $m$ be natural numbers, and let $x, y, p, q \in K$ with $p \ne 0$ and
$q \ne 0$. Write $U_n(x, y)$ for the $(p, q)$-analogue of the $r$-Fibonacci polynomial with
parameters $p, q, m$, and $\mathbb{V}_n(x, y)$ for the second-kind $(p, q)$-analogue of the
$r$-Lucas polynomial of type $s$ with the same parameters. Then for every natural number
$n \ge r$,
$$
\mathbb{V}_n(x, y) = U_{n+1}(x/p, y/p) + s\,y\,(q/p)^{n-r}\,U_{n-r}(x, y p^r q^m / q^r).
$$

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 3, part 1 (`integers-2025-A38-thm-3`). -/
public theorem pqRLucasSecond_eq_pqRFibonacci_add {K : Type*} [Field K] {r n : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) (s : ℕ) (x y p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    pqRLucasSecond r s x y p q m n
      = pqRFibonacci r (x / p) (y / p) p q m (n + 1)
        + s * y * (q / p) ^ (n - r) * pqRFibonacci r x (y * p ^ r * q ^ m / q ^ r) p q m (n - r)
    := by
  rw [pqRLucasSecond_eq_succ_mul_sub hr s x y p q hp m n,
    pqRFibonacci_div_succ_eq_add hr hn x y p q hp hq m]
  ring

/-- **Recurrence-type formula for second-kind (p, q)-Lucas polynomials.** Let $K$ be a field, let
$r \ge 1$, $s$ and $m$ be natural numbers, and let $x, y, p, q \in K$ with $p \ne 0$ and
$q \ne 0$. Write $U_n(x, y)$ for the $(p, q)$-analogue of the $r$-Fibonacci polynomial with
parameters $p, q, m$, and $\mathbb{V}_n(x, y)$ for the second-kind $(p, q)$-analogue of the
$r$-Lucas polynomial of type $s$ with the same parameters. Then for every natural number
$n \ge r$,
$$
\mathbb{V}_n(x, y) = x\,U_n(x, y) + (1 + s)\,(q/p)^{n-r}\,y\,U_{n-r}(x, y p^r q^m / q^r).
$$

The paper writes the second argument as $y p^r q^{m-r}$ and drops $p, q$ from the argument list
$(x, y p^r q^{m-r}, m)$; they are unchanged.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 3, part 3 (`integers-2025-A38-thm-3`). -/
public theorem pqRLucasSecond_eq_mul_add {K : Type*} [Field K] {r n : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) (s : ℕ) (x y p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    pqRLucasSecond r s x y p q m n
      = x * pqRFibonacci r x y p q m n
        + (1 + s) * (q / p) ^ (n - r) * y *
            pqRFibonacci r x (y * p ^ r * q ^ m / q ^ r) p q m (n - r) := by
  rw [pqRLucasSecond_eq_succ_mul_sub hr s x y p q hp m n,
    pqRFibonacci_div_succ_eq_add hr hn x y p q hp hq m]
  ring

end MetaMathlibExt
