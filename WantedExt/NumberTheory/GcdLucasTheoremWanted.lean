/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.NumberTheory.ChoosePowMulModEq
public import MathlibExt.NumberTheory.ExistsUniqueRadicalExpansionCoeffs
public import MathlibExt.NumberTheory.GcdPowAddNegOnePow
public import MathlibExt.NumberTheory.PrimeDvdChoosePowMulPowMul
public import MathlibExt.NumberTheory.PrimeDvdOfDvdRadicalCoeffsGcd
public import MathlibExt.NumberTheory.PrimeDvdPowAddOfDvdRadicalCoeffsGcd
public import MathlibExt.NumberTheory.RadicalCoefficientCommonPrime
public import MathlibExt.NumberTheory.RadicalCoefficientGcdStep
public import MathlibExt.NumberTheory.GcdLucasTheoremGcdRadicalExpansionCoeffsEqOne
public import MathlibExt.NumberTheory.GcdLucasTheoremGcdSqrtExpansionCoeffs
public import MathlibExt.NumberTheory.GcdLucasTheoremGcdRadicalExpansionCoeffsEqOneOfCoprime
public import MathlibExt.NumberTheory.GcdLucasTheoremGcdPrimeRootExpansionCoeffs

/-!
# Greatest common divisors of radical-expansion coefficients and Lucas's theorem

Statements from John Ferdinands and Timothy Ferdinands, *Greatest Common Divisors and Lucas's
Theorem*, Journal of Integer Sequences 28 (2025), Article 25.2.2. Write
`(u + v^{1/N})^n = a_{n,0} + a_{n,1} v^{1/N} + ⋯ + a_{n,N-1} v^{(N-1)/N}` with integer
coefficients; the statements take the coefficient family as a hypothesis-constrained
function, as the paper does, with `v^{1/N}` the real `Real.rpow` root and `v^{i/N}` its
`i`-th power. `gcd_radical_expansion_coeffs_eq_one_of_coprime` is proved in
`MathlibExt.NumberTheory.GcdLucasTheoremGcdRadicalExpansionCoeffsEqOneOfCoprime`, and
`gcd_prime_root_expansion_coeffs` is proved in
`MathlibExt.NumberTheory.GcdLucasTheoremGcdPrimeRootExpansionCoeffs`. Lucas's
theorem itself is Mathlib's `Choose.choose_modEq_prod_range_choose_nat`;
Corollaries 12 and 13 follow from `Choose.choose_modEq_choose_mod_mul_choose_div_nat` in a few
lines and are not restated.
-/
