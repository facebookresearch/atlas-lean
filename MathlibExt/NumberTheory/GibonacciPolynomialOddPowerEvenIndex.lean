/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.FibonacciPolynomialOddPowerSub
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily

/-!
# Odd-power series over Fibonacci polynomials

For positive real `x`, positive natural shift `k`, and natural `m`, the Catalan identity and the
expansion of the difference of two `(2 * m + 1)`-st powers express each summand as a scaled
difference of reciprocal powers. The lower center is `2 * L`, with `L = (k + 1) / 2` for odd `k`
and `L = k / 2 + 1` for even `k`. The odd-index series has lower center `2 * M + 1`, with
`M = (k + 1) / 2` for odd `k` and `M = k / 2` for even `k`. In both series, each center is
strictly larger than `k`. The explicit positivity hypothesis on `x` ensures that the
shifted Fibonacci values are nonzero and that the reciprocal powers are summable.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, Theorems 1.5 and 1.7 (p. 149),
  using Lemmas 2.1–2.5 and 4.1 (see §4, pp. 154–155).
* Thomas Koshy, *Sums Involving Gibonacci Polynomial Squares*, The Fibonacci Quarterly
  61 (2023), no. 2, 98–104, §1.1, Eq. (4), and §1.3, Lemmas 1–2, cited by Lin and Zhou
  for the Catalan and telescoping identities.
* The summand reduction generalizes `tsum_fibPoly_cube_even_index` in
  `MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeEvenIndex`. It also uses
  `pos_of_gibonacci_recurrence` from
  `MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily`.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1
local notation "𝔏[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2 + 1)
local notation "𝔐[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2)

-- Factoring the Catalan denominator gives a difference of reciprocals at any center `a > k`.
private theorem fibPoly_odd_power_quotient {x : ℝ} (hx : 0 < x) {a k : ℕ}
    (hk : 0 < k) (ha : k < a) (m : ℕ) :
    let F (i : ℕ) : ℝ := aeval x (𝔣 i)
    (x ^ 2 + 4) ^ m * (F (a + k) ^ (2 * m + 1) - F (a - k) ^ (2 * m + 1)) /
        (F a ^ 2 - (-1) ^ (a + k) * F k ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * (1 / F (a - k) ^ (2 * m + 1) - 1 / F (a + k) ^ (2 * m + 1)) := by
  let F (i : ℕ) : ℝ := aeval x (𝔣 i)
  have hpos : ∀ n, 0 < F (n + 1) :=
    pos_of_gibonacci_recurrence hx (fun n ↦ F (n + 1))
      (fun n ↦ by simp [F, Nat.add_right_comm n 2 1]) (by simp [F]) (by simpa [F] using hx)
  have hne (i : ℕ) (hi : 0 < i) : F i ≠ 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (hpos n).ne'
  have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq ha.le).1
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, pow_succ (-1 : ℝ) (a + k),
    mul_neg_one] at hcat
  have hprod : F a ^ 2 - (-1) ^ (a + k) * F k ^ 2 = F (a - k) * F (a + k) := by
    dsimp only [F]
    linear_combination -hcat
  change _ / (F a ^ 2 - (-1) ^ (a + k) * F k ^ 2) ^ (2 * m + 1) = _
  have hplus : 0 < a + k := hk.trans_le (Nat.le_add_left k a)
  rw [hprod, mul_pow, div_sub_div _ _ (pow_ne_zero _ (hne _ (by omega)))
    (pow_ne_zero _ (hne _ hplus)), one_mul, mul_one, ← mul_div_assoc]

/-- **Odd-power series over even-indexed Fibonacci polynomials.** Let $x > 0$ be real, let $f_n$
and $\ell_n$ denote the Fibonacci and Lucas polynomials evaluated at $x$, given by $f_0 = 0$,
$f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and the recurrence $z_{n+2} = x z_{n+1} + z_n$ for both, and
let $k$ be a positive integer and $m$ a natural number. Put $L = (k + 1)/2$ if $k$ is odd and
$L = k/2 + 1$ if $k$ is even. If $k$ is odd, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} f_{2(n+L)(2m+1-2j)}
\ell_{k(2m+1-2j)}}{\left(f_{2(n+L)}^2 + f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r-1}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} (-1)^j \ell_{2(n+L)(2m+1-2j)}
f_{k(2m+1-2j)}}{\left(f_{2(n+L)}^2 - f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r}^{2m+1}}.$$

These are the source's sums over $n \ge L$ with the summation index shifted to start at $0$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.5 (`fq-2024-linzhou02172024-thm-1.5`). -/
public theorem tsum_fibPoly_odd_pow_even_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔣 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔏[k]))) ^ 2 + aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r - 1)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔩 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔏[k]))) ^ 2 - aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r)) ^ (2 * m + 1)) := by
  let F (i : ℕ) : ℝ := aeval x (𝔣 i)
  have hpow : 0 < 2 * m + 1 := by omega
  constructor
  · intro ho
    have hstart : 2 * 𝔏[k] = k + 1 := by
      rw [ite_eq_left ho]
      obtain ⟨t, ht⟩ := ho
      omega
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m * (1 / F (2 * n + 1) ^ (2 * m + 1) -
          1 / F (2 * n + 1 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        let i := n + 𝔏[k]
        have hi : k < 2 * i := by dsimp [i]; omega
        have hlo : 2 * i - k = 2 * n + 1 := by dsimp [i]; omega
        have hhi : 2 * i + k = 2 * n + 1 + 2 * k := by dsimp [i]; omega
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub hi.le m).1 ho)
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X, pow_mul (-1 : ℝ) (2 * i), (even_two_mul i).neg_one_pow, one_pow,
          mul_one, hlo, hhi] at hnum
        have hquot := fibPoly_odd_power_quotient hx hk hi m
        simp only [pow_add (-1 : ℝ) (2 * i) k, (even_two_mul i).neg_one_pow,
          one_mul, ho.neg_one_pow, neg_one_mul, sub_neg_eq_add] at hquot
        simpa only [F, hlo, hhi, hnum] using hquot
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_odd hx (Or.inl rfl) ho hpow]
  · intro he
    have hstart : 2 * 𝔏[k] = k + 2 := by
      rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
      obtain ⟨t, ht⟩ := he
      omega
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m * (1 / F (2 * n + 2) ^ (2 * m + 1) -
          1 / F (2 * n + 2 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        let i := n + 𝔏[k]
        have hi : k < 2 * i := by dsimp [i]; omega
        have hlo : 2 * i - k = 2 * n + 2 := by dsimp [i]; omega
        have hhi : 2 * i + k = 2 * n + 2 + 2 * k := by dsimp [i]; omega
        have hiOdd : Odd (2 * i + 1) := ⟨i, rfl⟩
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub hi.le m).2 he)
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X, pow_mul (-1 : ℝ) (2 * i + 1), hiOdd.neg_one_pow, hlo, hhi] at hnum
        have hquot := fibPoly_odd_power_quotient hx hk hi m
        simp only [pow_add (-1 : ℝ) (2 * i) k, (even_two_mul i).neg_one_pow,
          he.neg_one_pow, one_mul] at hquot
        simpa only [F, hlo, hhi, hnum] using hquot
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_even hx (Or.inl rfl) he hpow]

/-- **Odd-power series over odd-indexed Fibonacci polynomials.** Let $x > 0$ be real, let $f_n$
and $\ell_n$ denote the Fibonacci and Lucas polynomials evaluated at $x$, given by $f_0 = 0$,
$f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and the recurrence $z_{n+2} = x z_{n+1} + z_n$ for both, and
let $k$ be a positive integer and $m$ a natural number. Put $M = (k + 1)/2$ if $k$ is odd and
$M = k/2$ if $k$ is even. If $k$ is odd, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} (-1)^j f_{(2(n+M)+1)(2m+1-2j)}
\ell_{k(2m+1-2j)}}{\left(f_{2(n+M)+1}^2 - f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} \ell_{(2(n+M)+1)(2m+1-2j)}
f_{k(2m+1-2j)}}{\left(f_{2(n+M)+1}^2 + f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r-1}^{2m+1}}.$$

These are the source's sums over $n \ge M$ with the summation index shifted to start at $0$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.7 (`fq-2024-linzhou02172024-thm-1.7`). -/
public theorem tsum_fibPoly_odd_pow_odd_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔣 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔐[k]) + 1)) ^ 2 - aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔩 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔐[k]) + 1)) ^ 2 + aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r - 1)) ^ (2 * m + 1)) := by
  let F (i : ℕ) : ℝ := aeval x (𝔣 i)
  have hpow : 0 < 2 * m + 1 := by omega
  constructor
  · intro ho
    have hstart : 2 * 𝔐[k] + 1 = k + 2 := by
      rw [ite_eq_left ho]
      obtain ⟨t, ht⟩ := ho
      omega
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m * (1 / F (2 * n + 2) ^ (2 * m + 1) -
          1 / F (2 * n + 2 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        let a := 2 * (n + 𝔐[k]) + 1
        have ha : k < a := by dsimp [a]; omega
        have hlo : a - k = 2 * n + 2 := by dsimp [a]; omega
        have hhi : a + k = 2 * n + 2 + 2 * k := by dsimp [a]; omega
        have haOdd : Odd a := ⟨n + 𝔐[k], rfl⟩
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub ha.le m).1 ho)
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X, pow_mul (-1 : ℝ) a, haOdd.neg_one_pow, hlo, hhi] at hnum
        have hquot := fibPoly_odd_power_quotient hx hk ha m
        simp only [pow_add (-1 : ℝ) a k, haOdd.neg_one_pow, ho.neg_one_pow,
          neg_mul_neg, one_mul] at hquot
        simpa only [F, hlo, hhi, hnum] using hquot
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inl rfl) ho hpow]
  · intro he
    have hstart : 2 * 𝔐[k] + 1 = k + 1 := by
      rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
      obtain ⟨t, ht⟩ := he
      omega
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m * (1 / F (2 * n + 1) ^ (2 * m + 1) -
          1 / F (2 * n + 1 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        let a := 2 * (n + 𝔐[k]) + 1
        have ha : k < a := by dsimp [a]; omega
        have hlo : a - k = 2 * n + 1 := by dsimp [a]; omega
        have hhi : a + k = 2 * n + 1 + 2 * k := by dsimp [a]; omega
        have haOdd : Odd a := ⟨n + 𝔐[k], rfl⟩
        have haEven : Even (a + 1) := ⟨n + 𝔐[k] + 1, by dsimp [a]; omega⟩
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub ha.le m).2 he)
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X, pow_mul (-1 : ℝ) (a + 1), haEven.neg_one_pow, one_pow, mul_one,
          hlo, hhi] at hnum
        have hquot := fibPoly_odd_power_quotient hx hk ha m
        simp only [pow_add (-1 : ℝ) a k, haOdd.neg_one_pow, he.neg_one_pow,
          mul_one, neg_one_mul, sub_neg_eq_add] at hquot
        simpa only [F, hlo, hhi, hnum] using hquot
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inl rfl) he hpow]

end MetaMathlibExt
