/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.PowerWeightedGeometricSum
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSum
public import MathlibExt.FieldTheory.Finite.DilatedPowerSumPermutationPolynomial
public import MathlibExt.FieldTheory.Finite.MonomialPermutationPolynomial
public import MathlibExt.FieldTheory.Finite.OrderedPartitionCongruence
public import MathlibExt.FieldTheory.Finite.PowerSumCriterion
public import MathlibExt.FieldTheory.Finite.ShiftedPowerSumPermutationPolynomial
public import MathlibExt.Algebra.OrderedPartitionPermutationPolynomials

/-!
# Permutation polynomials of the form `∑ n^t X^(n+a)` and related lemmas

This module re-exports, from `MathlibExt.Algebra.OrderedPartitionPermutationPolynomials`, the
proved statement `MetaMathlibExt.prime_dvd_sum_compositions_mul_prod_pow` from Chandan Kumar
Vishwakarma and Rajesh P. Singh, *A Congruence Identity on Ordered Partitions Using Permutation
Polynomials*, INTEGERS 24 (2024), Article A12, about permutation polynomials over `𝔽_p`, along
with its other imports. Permutation polynomials use MathlibExt's
`Polynomial.IsPermutationPolynomial` (bijective evaluation map).

The power-sum criterion `injective_iff_sum_pow_eq` is proved in
`MathlibExt.FieldTheory.Finite.PowerSumCriterion`, which this module imports.
Proved in `MathlibExt.FieldTheory.Finite.MonomialPermutationPolynomial`, also imported here:
the monomial criterion the paper quotes (`isPermutationPolynomial_X_pow_iff_coprime`).
-/
