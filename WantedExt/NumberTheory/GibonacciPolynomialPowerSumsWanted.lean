/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Infinite sums involving powers of gibonacci polynomials

Statements from Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024.

`tsum_lucasPoly_even_pow_even_index` is proved in
`MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyEvenPowEvenIndex`.

The Fibonacci polynomials `f_n(x)` (`f_0 = 0`, `f_1 = 1`) and Lucas polynomials `ℓ_n(x)`
(`ℓ_0 = 2`, `ℓ_1 = x`), both with `g_{n+2} = x g_{n+1} + g_n`, are the existing
`generalizedFibonacciPolynomial` sequences over `ℤ[X]`; `Δ² = x² + 4`. Real-variable statements
evaluate them with `Polynomial.aeval`.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.FibonacciPolynomialOddPowerSub
public import MathlibExt.NumberTheory.GibonacciPolynomialEvenPowerOddIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialOddPowerEvenIndex
public import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeEvenIndex
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.GibonacciPolynomialEvenPowerEvenIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsFibPolyPowEvenSub
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex
public import MathlibExt.NumberTheory.LucasOddIndexCubicSums
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsLucasCubeOddIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowEvenIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowOddIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyEvenPowOddIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumFibCubeOddIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyEvenPowEvenIndex

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- The Fibonacci polynomials `f_n(x)`. -/
local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1

/-- The Lucas polynomials `ℓ_n(x)`. -/
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1

/-- The paper's lower summation limit `L`: `(k + 1)/2` for odd `k`, `k/2 + 1` for even `k`. -/
local notation "𝔏[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2 + 1)

/-- The paper's lower summation limit `M`: `(k + 1)/2` for odd `k`, `k/2` for even `k`. -/
local notation "𝔐[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2)

/-- The paper's index `s`: `2r - 1` for odd `k`, `2r` for even `k`. -/
local notation "𝔰[" k ", " r "]" => ite (Odd k) (2 * r - 1) (2 * r)

/-- The paper's index `t`: `2r` for odd `k`, `2r - 1` for even `k`. -/
local notation "𝔱[" k ", " r "]" => ite (Odd k) (2 * r) (2 * r - 1)



end

end MetaMathlibExt
