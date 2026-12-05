/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
public import MathlibExt.NumberTheory.OddPartFactorialTwoAdicExistsTwoAdicOddDoubleFactorialLimit
public import MathlibExt.NumberTheory.OddPartFactorialTwoAdicBitOffset
public import MathlibExt.NumberTheory.OddErasedProductSquareCongruence
public import MathlibExt.NumberTheory.ShiftedOddProductPowers
public import MathlibExt.NumberTheory.OddProductBlockInitialSegment

/-!
# Statements on the odd part of dyadic factorials

These statements accompany Donald M. Davis, [*Some 2-adic Integers Related to the Odd Part of
2^e!*](https://cs.uwaterloo.ca/journals/JIS/VOL29/Davis/davis9.pdf), Journal of Integer
Sequences 29 (2026), Article 26.3.1.

Congruences in `ℤ` and `ℕ` are represented by divisibility of an integer difference, while
congruences in `ℤ_[2]` are represented by divisibility by a power of `2`.

The initial-segment congruence for `oddProductBlock` is proved in
`MathlibExt.NumberTheory.OddProductBlockInitialSegment`.
-/

namespace MetaMathlibExt

@[expose] public section


/--
**Odd part of a dyadic factorial as a product of odd blocks.** For every natural number
$e \ge 1$,
$$\mathrm{od}((2^e)!) = \prod_{m=2}^{e} h(m)^{e+1-m},$$
where $\mathrm{od}(n)$ is the odd part of $n$ and $h(m)$ is the product of the odd numbers from
$2^{m-1}+1$ to $2^m-1$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Proposition 3.
-/
public theorem_wanted oddPart_factorial_eq_prod_h (e : ℕ) (he : 1 ≤ e) :
    oddPart (Nat.factorial (2 ^ e)) =
      ∏ m ∈ Finset.Icc 2 e, oddProductBlock m ^ (e + 1 - m)

/--
**$\hat\sigma_1$ of the odd numbers below $2^e$.** Let $e \ge 2$ and let $S_e$ be the set of odd
natural numbers $i$ with $1 \le i < 2^e$, regarded as a multiset of integers with $n$ elements,
and write $\sigma_k$ for the elementary symmetric function of degree $k$. Then the reversed
elementary symmetric function $\hat\sigma_1(S_e) = \sigma_{n-1}(S_e)$ satisfies
$\hat\sigma_1(S_e) \equiv 2^{2e-2} \pmod{2^{2e-1}}$ in $\mathbb{Z}$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Lemma 18.
-/
public theorem_wanted reverseESymm_one_oddSet_congr (e : ℕ) (he : 2 ≤ e) :
    (2 : ℤ) ^ (2 * e - 1) ∣
      reverseESymm 1 (integerMultiset (oddBelowTwoPow e)) - (2 : ℤ) ^ (2 * e - 2)


end

end MetaMathlibExt
