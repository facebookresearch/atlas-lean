/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsBernoulliDerivatives
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsBernoulliSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsEulerNumberSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsEvenBinomialSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsFubiniIdentity
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsHypergeometricSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsIdentities
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsOddBinomialSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsReciprocalSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsSabarIdentity
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsSignedStirlingSum
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsVanishingStirlingSum
public import MathlibExt.Combinatorics.Enumerative.FubiniNumber
public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
public import MathlibExt.Combinatorics.Enumerative.AlzerRichardsIdentitiesSumChooseAddTwoDivChooseMulStirlingSecond

/-!
# Extensions of some combinatorial identities

Statements from Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial
Identities and Various Related Results*, INTEGERS 25 (2025), Article A61.

`S(n, k)` is `Nat.stirlingSecond`, `s(n, k)` is `signedStirlingFirst`, `B_n` is `bernoulli`
(`B_1 = -1/2`), and the ordered Bell numbers `a(n)` are `fubiniNumber`. Binomial coefficients
with a complex upper argument are `Ring.choose`, rising factorials `x^{\overline{n}}` are
`(ascPochhammer ℂ n).eval x` and falling factorials `z^{\underline{n}}` are
`(descPochhammer ℂ n).eval z`. Theorems 2, 8 and 9, Corollaries 1 and 2 and Lemmas 1-3 are read
from the primary paper; the other statements follow the extracted records.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset Polynomial

/-- **Closed form of the shifted Alzer–Richards binomial sum.** Let $m \ge 1$ be an integer and
$x$ a complex number, write $\binom{z}{k} = z(z-1)\cdots(z-k+1)/k!$ for complex $z$, and assume
$\binom{k-m+1/2-x}{k} \ne 0$ for $0 \le k \le \lfloor m/2 \rfloor$. Put
$$
S(x) = \sum_{k=0}^{\lfloor m/2 \rfloor}
\frac{\binom{m-k}{k} \binom{m+x}{m-k}}{2^{2k} \binom{k-m+1/2-x}{k}}.
$$
If $x \ne -m/2$ and $x \ne (1-m)/2$, then
$S(x) = \frac{x (x+m-1/2)}{(x+m/2)(x+(m-1)/2)} \binom{x+m}{m}$. If $m$ is even and
$x = -m/2$, then $S(x) = \frac{(-1)^{m/2}}{2^m \binom{(m-3)/2}{m/2}}$. If $m$ is odd and
$x = (1-m)/2$, then $S(x) = \frac{(-1)^{(m-1)/2} (m+1)}{2^m \binom{m/2-1}{(m-1)/2}}$.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Corollary 2 (iii), Equation (21). -/
theorem_wanted sum_choose_mul_choose_div_choose_shifted {m : ℕ} (hm : 1 ≤ m) {x : ℂ}
    (hx : ∀ k ≤ m / 2, Ring.choose ((k : ℂ) - m + 1 / 2 - x) k ≠ 0) :
    (x ≠ -(m : ℂ) / 2 → x ≠ (1 - (m : ℂ)) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k) =
        x * (x + m - 1 / 2) / ((x + m / 2) * (x + ((m : ℂ) - 1) / 2)) *
          Ring.choose (x + m) m) ∧
    (Even m → x = -(m : ℂ) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k) =
        (-1 : ℂ) ^ (m / 2) / (2 ^ m * Ring.choose (((m : ℂ) - 3) / 2) (m / 2))) ∧
    (Odd m → x = (1 - (m : ℂ)) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k) =
        (-1 : ℂ) ^ ((m - 1) / 2) * (m + 1) /
          (2 ^ m * Ring.choose ((m : ℂ) / 2 - 1) ((m - 1) / 2)))

end

end MetaMathlibExt
