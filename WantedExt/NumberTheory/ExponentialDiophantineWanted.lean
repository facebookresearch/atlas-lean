/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Exponential Diophantine equations `(p+a)^x ± p^y = z^2`

Statements from Shalini Choudhury and Naba Kanta Sarma,
"On the Diophantine Equations `(p+a)^x + p^y = z^2` and
`(p+a)^x - p^y = z^2` where `p` and `p+a` Are Odd
Primes", *INTEGERS* 26 (2026), Article A87
(<https://math.colgate.edu/~integers/vol26.html>).

Only the paper's new Diophantine conclusions are stated
here; its Theorem 1 is Mihăilescu's theorem, already
recorded as `MathlibExt.NumberTheory.MihailescuWanted.mihailescu`,
and its Theorems 2–5 (Fermat's little theorem and
Legendre-symbol laws, including quadratic reciprocity)
are already in Mathlib; all five are recorded as
covered in the source audit table.

Proved in `MathlibExt.NumberTheory.ExponentialDiophantine`:
Corollary 1, `19^x + 151^y` is never a square
(`MetaMathlibExt.pow19_add_pow151_ne_sq`).

Proved in `MathlibExt.NumberTheory.PowAddPowEqSqOddPrimes`:
Theorem 6, the solutions of `p^x + (p + a)^y = z^2` when
`a ≡ 0 (mod 4)` and `p ∣ a + 1`
(`MathlibExt.NumberTheory.ExponentialDiophantineWanted.pow_add_pow_eq_sq`).

Theorems 7 and 8 carry the Legendre-symbol hypothesis
`(a/p) = -1` (`legendreSym p a = -1`); both were checked
numerically on their first instances.
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.NumberTheory.ExponentialDiophantine
public import MathlibExt.NumberTheory.ExponentialDiophantineLegendreDifference
public import MathlibExt.NumberTheory.PowAddPowEqSqOddPrimes

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.ExponentialDiophantineWanted

end MathlibExt.NumberTheory.ExponentialDiophantineWanted
