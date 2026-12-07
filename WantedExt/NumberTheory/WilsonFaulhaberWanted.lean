/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wilson's theorem modulo `p^2` from Faulhaber polynomials

Statement from Claire Levaillant, "Wilson's Theorem
Modulo `p^2` Derived from Faulhaber Polynomials",
*INTEGERS* 24 (2024), Article A87
(<https://math.colgate.edu/~integers/vol24.html>).

Theorem 1: with `δ₀(k)` defined by
`k^(p-1) ≡ 1 + p δ₀(k) (mod p^2)` (so `δ₀(k)` is the
Fermat quotient `(k^(p-1) - 1) / p`), one has
`(p - 1)! ≡ -1 + p ∑_{k=1}^{p-1} δ₀(k) (mod p^2)`.
Verified for all odd primes `p ≤ 31` (it fails at
`p = 2`).

Also stated: Lemma 1 (the Hensel digit `t_k^{(0)}`),
Theorem 2 (the Faulhaber trailing coefficient `c₁(l)`),
Corollary 1 (Glaisher's Bernoulli form), Theorem 3 and
Lemma 3 (`mod p^3`), with the `p`-adic congruences in `ℚ`
read through `padicNorm`.

Not stated (see the source audit table): Lemma 2 and
Corollary 2 (false as printed), Proposition 1 (quoted,
false as printed at `k = 0`).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.NumberTheory.FermatQuotient
public import MathlibExt.NumberTheory.WilsonFermatQuotient
public import MathlibExt.NumberTheory.WilsonFaulhaberHenselDigit
public import MathlibExt.NumberTheory.WilsonFaulhaberCoefficients
public import MathlibExt.NumberTheory.WilsonFermatQuotientCubeDigits
public import MathlibExt.NumberTheory.WilsonGlaisherCongruence

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.WilsonFaulhaberWanted

end MathlibExt.NumberTheory.WilsonFaulhaberWanted
