/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Which integer divides the reverse of any of its multiples?

Statements from Mohamed Ayad and Rachid Bouchenna,
"Which Integer Divides the Reverse of Any of Its
Multiples?", *INTEGERS* 25 (2025), Article A37
(<https://math.colgate.edu/~integers/vol25.html>).

Digit reversal is MathlibExt's
`Nat.reverseDigits b n`. A *reverse divisor* is a
positive integer `n` whose decimal reversal is a
multiple `k * n` with `k ≥ 2` (the *quotient*); `n` has
the *property `P*`* if it divides the reversal of each
of its multiples. The main theorem (Theorem 3) says
`P*` holds exactly for the divisors of `99`. All
claims below were checked numerically (all reverse
divisors below `2 * 10^6`, and `P*` for the divisors
of `99` against all multiples below `3 * 10^5`).

Lemma 3, which uses the paper's Notation 1: `S_r = 10 9^r 89`
(the basic quotient-9 reverse divisor `11 (10^{r+2} - 1)`), is proved in
`MathlibExt.NumberTheory.Digits.ReverseDivisorReverseDivisorNineNonbasicBlocks`,
which this module publicly imports.
Not stated (see the source audit table): Theorem 2 (the
block structure of non-basic quotient-9 reverse
divisors), whose printed form is not symmetric and
admits non-reverse-divisors such as `1089 0 1089 1089`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.NumberTheory.Digits.BasicReverseDivisors
public import MathlibExt.NumberTheory.Digits.ReverseDivisibility
public import MathlibExt.NumberTheory.Digits.ReverseDivisor
public import MathlibExt.NumberTheory.Digits.ReverseDivisorBasicNineNoPStar
public import MathlibExt.NumberTheory.Digits.ReverseDivisorCoprime
public import MathlibExt.NumberTheory.Digits.ReverseDivisorFourDigits
public import MathlibExt.NumberTheory.Digits.ReverseDivisorQuotientFour
public import MathlibExt.NumberTheory.Digits.ReverseDivisorReverseDivisorNineNonbasicBlocks
public import MathlibExt.NumberTheory.Digits.ReverseDivisorHasPropertyPStarIffDvd
public import MathlibExt.NumberTheory.Digits.ReverseDivisorHasPropertyPStarOfDvd
public import MathlibExt.NumberTheory.Digits.ReverseDivisorExistsDvdReverseDigitsMul
public import MathlibExt.NumberTheory.Digits.ReverseDivisorPalindromeHasPropertyPStar
public import MathlibExt.NumberTheory.Digits.ReverseDivisorInfiniteDvdReverseDigitsMul
public import MathlibExt.NumberTheory.Digits.ReverseDivisorNoPStar

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Digits.ReverseDivisorWanted

-- The two basic reverse-divisor formulas are proved in
-- `MathlibExt.NumberTheory.Digits.BasicReverseDivisors`, which this module publicly imports.

end MathlibExt.NumberTheory.Digits.ReverseDivisorWanted
