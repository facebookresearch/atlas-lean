/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Congruence properties for the Delannoy triangle coefficients

Statements from Chahinaze Djadi and Hacène Belbachir,
"Congruence Properties for the Delannoy Triangle
Coefficients", *Journal of Integer Sequences* 29
(2026), Article 26.5.2
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Djadi/djadi6.html>).

The Delannoy triangle coefficient `C(n, k)_{[2]}` is
the Delannoy number `D(k, n - k)
= ∑_j C(k, j) C(n - k, j) 2^j` (this reading, rather
than `D(n, k)`, is forced by Theorems 1 and 9, both
verified numerically under it). For `k ≤ n` this
agrees with the existing
`MetaMathlibExt.ordinaryRiordanPascalLikeMatrix n k 1`
(the `r = 1` case of that Riordan array is documented
there as the Delannoy triangle; agreement checked
numerically for `n, k ≤ 9`), which is used below;
all statements only use `k ≤ n`. The central Delannoy
number `D_k = ∑_j C(k, j)^2 2^j` is the existing
`MetaMathlibExt.binomialPowerSeq 1 1 k`
`= ∑_j C(k, j) C(k + j, j)` (agreement checked
numerically for `k ≤ 11`). Also `q_p(2)` is the
existing `Int.fermatQuotient`, and the harmonic
numbers are taken in `ZMod m` (all denominators are
units at the stated ranges). All congruences were
verified numerically at small primes.

Lemma 12 (quoted from Sun) uses Sun's generalized
central trinomial coefficients `T_n(b, c)`, defined in
`MathlibExt.NumberTheory.TrinomialCoefficient`
as `MetaMathlibExt.generalizedCentralTrinomial`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
public import WantedExt.Combinatorics.Enumerative.GeneralizedMotzkinModPWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.LinearAlgebra.Matrix.OrdinaryRiordanPascalLikeMatrix
public import MathlibExt.NumberTheory.BinomialHarmonicExpansion
public import MathlibExt.NumberTheory.DelannoyBinomialSum
public import MathlibExt.NumberTheory.DelannoyBinomialCongruence
public import MathlibExt.NumberTheory.DelannoyCentralTrinomialBridge
public import MathlibExt.NumberTheory.DelannoyHarmonicCongruence
public import MathlibExt.NumberTheory.DelannoyPrimeCube
public import MathlibExt.NumberTheory.DelannoyPrimeCubeGeneralIndex
public import MathlibExt.NumberTheory.FermatQuotient
public import MathlibExt.NumberTheory.DelannoyTriangle
public import MathlibExt.NumberTheory.DelannoyTrinomialLegendre
