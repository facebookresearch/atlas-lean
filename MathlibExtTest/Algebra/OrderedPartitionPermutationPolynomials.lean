/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.OrderedPartitionPermutationPolynomials
import Mathlib.Algebra.Field.ZMod
import MathlibExt.Algebra.Polynomial.PowerWeightedGeometricSum
import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSum
import MathlibExt.FieldTheory.Finite.DilatedPowerSumPermutationPolynomial
import MathlibExt.FieldTheory.Finite.MonomialPermutationPolynomial
import MathlibExt.FieldTheory.Finite.OrderedPartitionCongruence
import MathlibExt.FieldTheory.Finite.PermutationPolynomial
import MathlibExt.FieldTheory.Finite.PowerSumCriterion
import MathlibExt.FieldTheory.Finite.ShiftedPowerSumPermutationPolynomial

namespace MathlibExtTest.Algebra.OrderedPartitionPermutationPolynomials

open MetaMathlibExt
open Finset

-- The largest permitted length for p = 5, with a multiple step and 4 ∤ t.
example : 5 ∣ ∑ j ∈ Icc 1 47,
    ∑ ω ∈ (Fintype.piFinset fun _ : Fin 3 => (Icc 1 21).image (3 * ·)).filter
        (fun ω => ∑ i, ω i = j * 4), (∏ i, ω i) ^ 3 :=
  prime_dvd_sum_compositions_mul_prod_pow (a := 3) (k := 21) (s := 3) (t := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

-- For p = 3 and t = 2, the extra divisibility hypothesis holds at k = 19.
example : 3 ∣ ∑ j ∈ Icc 1 28,
    ∑ ω ∈ (Fintype.piFinset fun _ : Fin 1 => (Icc 1 19).image (3 * ·)).filter
        (fun ω => ∑ i, ω i = j * 2), (∏ i, ω i) ^ 2 :=
  prime_dvd_sum_compositions_mul_prod_pow (a := 3) (k := 19) (s := 1) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

-- On a tiny instance the sum evaluates to 12.
example : (∑ j ∈ Icc 1 3,
    ∑ ω ∈ (Fintype.piFinset fun _ : Fin 1 => (Icc 1 7).image (1 * ·)).filter
        (fun ω => ∑ i, ω i = j * 2), (∏ i, ω i) ^ 1) = 12 := by
  decide

-- At s = p - 1 the single tuple contributes 81, which is 1 modulo 5.
example : (∑ j ∈ Icc 1 3,
    ∑ ω ∈ (Fintype.piFinset fun _ : Fin 4 => (Icc 1 1).image (3 * ·)).filter
        (fun ω => ∑ i, ω i = j * 4), (∏ i, ω i) ^ 1) = 81 := by
  decide

end MathlibExtTest.Algebra.OrderedPartitionPermutationPolynomials
