/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors

/-!
# Multiplying a Lucas period-set member by one of its prime factors

For integers $P$ and $Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence and $S(U)$ the set of
positive integers $n$ coprime to $Q$ whose period of $U$ modulo $n$ divides $n$. This module
proves `MetaMathlibExt.prime_mul_mem_lucasPeriodSet`: if $n \in S(U)$ and $\ell$ is a prime
dividing $n$, then $\ell n \in S(U)$, and under the coprimality condition on $P - Q - 1$ or
$Q - 1$ the product $\ell n$ also lies in the average set $S'(U)$ and has integral averages.
It is the case $m = \ell$ of `mul_mem_lucasPeriodSet_of_primeFactors`, whose multiplier $m$
may be any positive integer whose prime divisors all divide $n$.

## References

* [Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of Second
  Order Linear Recurrences* (Theorem 2.3, pp. 11–12)][krizek2024periodlengths].
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Multiplying a member of $S(U)$ by one of its prime factors.** Let $P, Q$ be integers with
$Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and let $S(U)$ be
the set of positive integers $n$ coprime to $Q$ whose period $\pi_U(n)$ modulo $n$ divides $n$. If
$n \in S(U)$ and $\ell$ is a prime dividing $n$, then $\ell n \in S(U)$. If moreover
$a + b - 1 \ne 0$ and $\gcd(a + b - 1, n) = 1$, or $a + b - 1 = 0$ and $\gcd(-b - 1, n) = 1$, then
$\ell n$ lies in $S'(U)$, the set of $t \in S(U)$ with $t \mid U_1 + \dots + U_t$, and $\ell n$
divides $w_1 + \dots + w_{\ell n}$ for every integer sequence $w$ with
$w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.3
(`integers-2024-A36-thm-2-3`). -/
public theorem prime_mul_mem_lucasPeriodSet (params : LucasSequenceParams) (n ℓ : ℕ)
    (hn : n ∈ lucasPeriodSet params) (hℓ : ℓ.Prime) (hℓn : ℓ ∣ n) :
    ℓ * n ∈ lucasPeriodSet params ∧
    ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (n : ℤ)) ∨
        (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (n : ℤ)) →
      ℓ * n ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (ℓ * n)) :=
  mul_mem_lucasPeriodSet_of_primeFactors params ℓ n hℓ.pos hn fun _ hp hpℓ =>
    (Nat.prime_dvd_prime_iff_eq hp hℓ).1 hpℓ ▸ hℓn

end

end MetaMathlibExt
