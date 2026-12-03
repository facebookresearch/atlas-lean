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

end

end MetaMathlibExt
