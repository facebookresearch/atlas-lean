/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Formulas involving Bernoulli and Stirling numbers of both kinds

This module re-exports the proved statement from Bakir Farhi,
"Formulas Involving Bernoulli and Stirling Numbers of Both
Kinds", *Journal of Integer Sequences* 28 (2025), Article 25.2.6
(<https://cs.uwaterloo.ca/journals/JIS/VOL28/Farhi/farhi26.tex>),
and any definitions that moved with it, from
`MathlibExt.NumberTheory.BernoulliSecondKindSumSignedStirlingSecondDivEq`,
along with its other imports
`MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst`,
`MathlibExt.NumberTheory.Bernoulli.BernoulliPolynomialFallingFactorial`,
`MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirling`,
`MathlibExt.NumberTheory.Bernoulli.BernoulliStirlingSum`,
`MathlibExt.NumberTheory.Bernoulli.StirlingInversion`,
`MathlibExt.NumberTheory.Bernoulli.WeightedStirlingSum`,
`MathlibExt.NumberTheory.BernoulliSecondKindBernoulliSecondEqNegSum`,
`MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirlingSum` and
`MathlibExt.NumberTheory.Bernoulli.FallingFactorialBernoulliPolynomial`.

Notation: `Bₙ` is Mathlib's `bernoulli`, `Bₙ(X)` is
Mathlib's `Polynomial.bernoulli`, `S(n,k)` is
`Nat.stirlingSecond`, the signed Stirling numbers of the
first kind `s(n,k)` are MathlibExt's `signedStirlingFirst`,
`X^{\underline n}` is Mathlib's falling-factorial
polynomial `descPochhammer`, and the Bernoulli numbers of the
second kind `Bₙ^*` (exponential generating function
`t / log(1 + t)`, in Roman's normalization) are
MathlibExt's `MetaMathlibExt.MetaMathlibExt.bernoulliSecond`. The paper's `ℕ` is the positive
integers.
-/
module

public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
public import MathlibExt.NumberTheory.Bernoulli.BernoulliPolynomialFallingFactorial
public import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirling
public import MathlibExt.NumberTheory.Bernoulli.BernoulliStirlingSum
public import MathlibExt.NumberTheory.Bernoulli.StirlingInversion
public import MathlibExt.NumberTheory.Bernoulli.WeightedStirlingSum
public import MathlibExt.NumberTheory.BernoulliSecondKindBernoulliSecondEqNegSum
public import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirlingSum
public import MathlibExt.NumberTheory.Bernoulli.FallingFactorialBernoulliPolynomial
public import MathlibExt.NumberTheory.BernoulliSecondKindSumSignedStirlingSecondDivEq
