/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
public import MathlibExt.NumberTheory.AlternatingChooseSums
public import MathlibExt.NumberTheory.HigherOrderHarmonic
public import MathlibExt.NumberTheory.WolstenholmeBinomialCongruence
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtension
public import MathlibExt.NumberTheory.WolstenholmeCongruenceEquivalence
public import MathlibExt.NumberTheory.WolstenholmePairedBinomialCongruence
public import MathlibExt.NumberTheory.WolstenholmePolynomialParts
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeOfNormLe
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeZpowValuation
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSeven

/-!
# Extensions of Wolstenholme's theorem by binomial coefficients

Statements from Kehila's INTEGERS paper on `binom(np, kp)` modulo powers of `p`.
A rational congruence `x ≡ y (mod p^s)` (both sides `p`-integral) is written
`x - y = 0 ∨ s ≤ padicValRat p (x - y)`. The generalized harmonic numbers
`H_{p-1}(s) = ∑_{j=1}^{p-1} j^{-s}` are `higherHarmonic (p - 1) s`, and the
multiple harmonic sum `H_{p-1}(1, 1) = ∑_{1 ≤ i < j ≤ p-1} 1 / (i j)` is written
out with a strict inner range. Where the modulus is `p^{s + v_p(B)}` with an integer
`B`, the congruence is `X = 0 ∨ (B ≠ 0 ∧ s + padicValRat p B ≤ padicValRat p X)`, so
`B = 0` (`v_p(B) = ∞`) demands equality. The higher `p`-adic mean value theorem
`norm_sub_taylor_le_zpow_valuation`, stated over `K = ℚ_p` for an ultrametric normed
`ℚ_p`-space `B`, is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeZpowValuation`. The theorem
`norm_sub_taylor_le_of_norm_le` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeOfNormLe`. The theorem
`ringChoose_mul_prime_sub_congr_pow_six` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix`. The theorem
`ringChoose_mul_prime_sub_congr_pow_seven` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSeven`.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-! ### Higher `p`-adic mean value theorem -/

/-! ### The general congruence for `binom(np, kp)` -/

/-- **Congruence for $\binom{np}{kp}$ with the coefficients $\bar C_{ji}$.** Let $p$ be a prime,
let $m$ and $k$ be natural numbers with $m + 1 < p$, and let $n$ be an integer. For an integer
$x$ and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and set
$\binom{x}{r} = 0$ for negative $r$. Let
$$\bar C_{00} = \left( \binom{m-k}{m} + \binom{k+m-n}{m} + (-1)^{m+1} \binom{n-1}{m} - 1 \right)
\binom{n}{k},$$
let $\bar C_{ji} = \binom{n}{j} \binom{m-n}{m-j} \binom{n-j}{k-i}$, and let
$$X = \binom{np}{kp} - \binom{n}{k} - \bar C_{00} -
\sum_{1 \le i < j \le m} \bar C_{ji} \binom{jp}{ip}.$$
Then either $X = 0$, or $\binom{n}{m+1} \ne 0$ and
$v_p(X) \ge m + 1 + v_p\big(\binom{n}{m+1}\big)$, where $v_p$ is the $p$-adic valuation on
$\mathbb{Q}$. With $v_p(0) = \infty$ this says $X \equiv 0 \pmod{p^{m+1+v_p(\binom{n}{m+1})}}$.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Lemma 4
(`integers-2026-A32-lem-4`). -/
public theorem_wanted ringChoose_mul_prime_sub_congr_cbar (p m k : ℕ) (n : ℤ) (hp : p.Prime)
    (hmp : m + 1 < p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let C00 : ℚ :=
      (C ((m : ℤ) - k) m + C ((k : ℤ) + m - n) m + (-1) ^ (m + 1) * C (n - 1) m - 1) * C n k
    let Cbar : ℕ → ℕ → ℚ := fun j i =>
      C n j * C ((m : ℤ) - n) (m - j) * (if i ≤ k then C (n - j) (k - i) else 0)
    let X : ℚ := C (n * p) (k * p) - C n k -
      (C00 + ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Ico 1 j, Cbar j i * C ((j * p : ℕ) : ℤ) (i * p))
    X = 0 ∨ (C n (m + 1) ≠ 0 ∧
      ((m + 1 : ℕ) : ℤ) + padicValRat p (C n (m + 1)) ≤ padicValRat p X)

/-- **The congruence for $\binom{np}{kp}$ with symmetrized coefficients.** Let $p$ be a prime,
let $m$ and $k$ be natural numbers with $m + 1 < p$, and let $n$ be an integer. For an integer
$x$ and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, for a rational
number $x$ write $(x)_r = x(x-1)\cdots(x-r+1)$ for the falling factorial, and let $v_p$ be the
$p$-adic valuation on $\mathbb{Q}$. Put
$$
C'_{00} = \left(\binom{m-k}{m} + \binom{k+m-n}{m} + (-1)^{m+1} \binom{n-1}{m} - 1\right)
\binom{n}{k}
$$
and, for $2 \le j \le m$ and $1 \le i \le \lfloor j/2 \rfloor$,
$$
C'_{ji} = \varepsilon_{ji} \, \frac{(n-k)_{j-i} \, (k)_i + (n-k)_i \, (k)_{j-i}}{j!}
\binom{m-n}{m-j} \binom{n}{k},
$$
where $\varepsilon_{ji} = 1/2$ if $j = 2i$ and $\varepsilon_{ji} = 1$ otherwise. Let
$$
X = \binom{np}{kp} - \binom{n}{k} - C'_{00} -
\sum_{j=2}^{m} \sum_{i=1}^{\lfloor j/2 \rfloor} C'_{ji} \binom{jp}{ip}.
$$
Then either $X = 0$, or $\binom{n}{m+1} \ne 0$ and
$v_p(X) \ge m + 1 + v_p\big(\binom{n}{m+1}\big)$. That is, $\binom{np}{kp} - \binom{n}{k}$ is
congruent to $C'_{00} + \sum_{j, i} C'_{ji} \binom{jp}{ip}$ modulo
$p^{m+1+v_p(\binom{n}{m+1})}$, and equal to it when $\binom{n}{m+1} = 0$.

The paper allows $n \in \mathbb{Z}_p$; only integers $n$ are covered here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 4
(`integers-2026-A32-thm-4`). -/
public theorem_wanted ringChoose_mul_prime_sub_congr_cprime (p m k : ℕ) (n : ℤ) (hp : p.Prime)
    (hmp : m + 1 < p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let ff : ℚ → ℕ → ℚ := fun x i => ∏ t ∈ Finset.range i, (x - t)
    let C00 : ℚ :=
      (C ((m : ℤ) - k) m + C ((k : ℤ) + m - n) m + (-1) ^ (m + 1) * C (n - 1) m - 1) * C n k
    let Cp : ℕ → ℕ → ℚ := fun j i =>
      (if j = 2 * i then (1 / 2 : ℚ) else 1) *
        ((ff ((n : ℚ) - k) (j - i) * ff k i + ff ((n : ℚ) - k) i * ff k (j - i)) / j.factorial *
          C ((m : ℤ) - n) (m - j) * C n k)
    let X : ℚ := C (n * p) (k * p) - C n k -
      (C00 + ∑ j ∈ Finset.Icc 2 m, ∑ i ∈ Finset.Icc 1 (j / 2), Cp j i * C ((j * p : ℕ) : ℤ) (i * p))
    X = 0 ∨ (C n (m + 1) ≠ 0 ∧
      ((m + 1 : ℕ) : ℤ) + padicValRat p (C n (m + 1)) ≤ padicValRat p X)

/-! ### Explicit congruences modulo `p^3`, ..., `p^7` -/

/-- **The congruence for $\binom{np}{kp}$ modulo $p^4$ via $\binom{2p}{p}$ alone.** Let
$p \ge 7$ be a prime, let $k$ be a natural number and let $n$ be an integer. For an integer $x$
and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and let $v_p$ be the
$p$-adic valuation on $\mathbb{Q}$, with the convention $v_p(0) = 0$. Let
$$
X = \binom{np}{kp} - \binom{n}{k} - \frac{nk(n-k)}{4} \binom{n}{k} \left(\binom{2p}{p} - 2\right).
$$
Then either $X = 0$ or $v_p(X) \ge 4 + v_p\big(\binom{n}{4}\big)$. In particular, when
$\binom{n}{4} = 0$, that is $n \in \{0, 1, 2, 3\}$, the conclusion is only that $X = 0$ or
$v_p(X) \ge 4$.

Equality cannot be demanded when $\binom{n}{4} = 0$: for $p = 7$, $n = 3$ and $k = 1$ one has
$X = 100842 = 6 \cdot 7^5$. The paper allows $n \in \mathbb{Z}_p$; only integers $n$ are covered
here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 6
(`integers-2026-A32-thm-6`). -/
public theorem_wanted ringChoose_mul_prime_sub_congr_pow_four_two_mul (p k : ℕ) (n : ℤ)
    (hp : p.Prime) (hp7 : 7 ≤ p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let X : ℚ := C (n * p) (k * p) - C n k -
      (n : ℚ) * k * (n - k) / 4 * C n k * (((2 * p).choose p : ℚ) - 2)
    X = 0 ∨ 4 + padicValRat p (C n 4) ≤ padicValRat p X

end

end MetaMathlibExt
