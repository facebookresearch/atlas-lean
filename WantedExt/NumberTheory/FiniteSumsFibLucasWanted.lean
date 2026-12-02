/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite sums involving Fibonacci and Lucas numbers

Statements from Fatima Zohra Bensaci, Rachid Boumahdi, and
Laala Khaldi, "Finite Sums Involving Fibonacci and Lucas
Numbers", *Journal of Integer Sequences* 27 (2024), Article
24.7.2
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Boumahdi/boumahdi12.tex>).

Notation: `α = (1 + √5)/2` and `β = (1 - √5)/2` are
`fibAlpha`/`fibBeta`; `Fₙ` is `Nat.fib`, `Lₙ` is
MathlibExt's `lucasNumber`, `Bₙ` is Mathlib's `bernoulli`,
`Gₙ` is MathlibExt's `genocchiNumber`, and the Euler
(secant) numbers `Eₙ` (exponential generating function
`2/(eᵗ + e⁻ᵗ)`) are `eulerSecNumber`, wrapping MathlibExt's
`chapter5EulerEven`. Several printed statements are false
as printed; each is stated below in a corrected form verified
by exact symbolic evaluation in `ℚ(√5)`, with the correction
documented at the declaration, except Theorem 11, whose
corrected form is proved in
`MathlibExt.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff`:

* Corollary 2's factor `β⁻ⁿ` gives the sum `2ᵐ`, not `0`;
  the `x = -β` specialization of Theorem 1 has `(-β)^{m-n}`.
* Corollary 6 needs `m ≥ 1` (at `m = 0` the sum is `2`).
* Theorem 11's inner sum omits the contribution of the
  `2/D` term of `(e^{αD} + e^{βD})/D`; the corrected inner
  coefficient (with the extra `2√5^{n+1} G_{n+1}/(n+1)`
  term) is `genLucasCoeff`, defined in
  `MathlibExt.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff`.
  Corollaries 12–14 and Theorem 20
  inherit this correction; Corollary 12 also has
  `β^{m-n}` for `(-β)^{m-n}` as printed.
* Theorems 15 and 18 need the full multinomial coefficient
  `n! / (∏ jᵢ! ∏ ℓᵢ!)`; the paper's displayed definition
  omits the `ℓᵢ!` factors.
* Theorem 20's factors `L_{n-jᵢ+1}/(n-jᵢ+1)` are also wrong;
  the corrected form convolves `genLucasCoeff`.
* Theorem 23 is ill-formed as printed (the summation index
  `n` collides with the free `n` of the left side) and is
  not stated; see the source-audit ledger.
-/
module

public import MathlibExt.NumberTheory.FiniteSumsFibLucasMultinomial

public import MathlibExt.NumberTheory.FiniteSumsFibLucasGenocchiSums

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import MathlibExt.NumberTheory.BernoulliFibonacciExpansion
public import MathlibExt.NumberTheory.BernoulliFibonacciMultinomial
public import MathlibExt.NumberTheory.BernoulliFibonacciVanishing
public import MathlibExt.NumberTheory.EulerLucasBinomialSum
public import MathlibExt.NumberTheory.ForwardDiffPow
public import MathlibExt.NumberTheory.GenocchiNumber
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.Combinatorics.Enumerative.GarabedianGenocchiFormula
public import MathlibExt.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt


end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
