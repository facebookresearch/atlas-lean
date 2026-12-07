/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A new formula for the sum of integer powers

Statements from Peiran Ding, Yanjun Zhu and Lei Wang,
"A New Formula for the Sum of Integer Powers Based on
Elementary Matrix Theory", *INTEGERS* 25 (2025),
Article A98
(<https://math.colgate.edu/~integers/vol25.html>).

Theorem 1 is the Girard-Waring formula for the trace
of a power of a real `2 × 2` matrix in terms of its
trace and determinant. It is proved in
`MathlibExt.LinearAlgebra.PowerSumMatrix` and re-exported here.
Lemma 3 is the Beta integral
`∫₀¹ x^r (1 - x)^r dx = 1 / ((2r + 1) * C(2r, r))`
for positive integers `r`; it is proved for every `r : ℕ`
(at `r = 0` both sides are `1`) as
`intervalIntegral.integral_pow_one_sub_pow` in
`MathlibExt.Analysis.SpecialFunctions.Gamma.BetaPowerProduct`
and re-exported here.

Lemmas 1 and 2 decompose `S(n, k) = 1^k + ⋯ + n^k`
into traces of `diag(i, 2s + 1 - i)`, `s = ⌊n/2⌋`;
Theorem 2, proved in `MathlibExt.LinearAlgebra.PowerSumMatrix`,
is the finite power-sum formula with
`W(n, r) = ∑_{i=1}^n (i/(n+1))^r (1 - i/(n+1))^r`;
Theorem 3's `≈` (as `n → ∞`) is read as asymptotic
equivalence, the reading used in the paper's proof of
Theorem 4; Theorem 4 is the combinatorial identity.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.SpecialFunctions.Gamma.BetaPowerProduct
public import MathlibExt.LinearAlgebra.PowerSumMatrix
public import MathlibExt.LinearAlgebra.PowerSumMatrixBinomialRatio
public import MathlibExt.LinearAlgebra.PowerSumMatrixOddTrace
public import MathlibExt.LinearAlgebra.PowerSumMatrixPairTrace
