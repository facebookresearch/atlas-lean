/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumTotient

example : ∑ a ∈ Finset.Icc 1 7, Nat.gcd a 6 = ∑ d ∈ Nat.divisors 6, d.totient * (7 / d) :=
  MetaMathlibExt.sum_gcd_Icc_eq_totient_floor 7 6 (by decide)

example :
    (7 : ℝ) * (∑ d ∈ Nat.divisors 6, (d.totient : ℝ) / d) -
      (∑ a ∈ Finset.Icc 1 7, Nat.gcd a 6 : ℕ) ∈ Set.Icc (0 : ℝ) 6 :=
  MetaMathlibExt.fixed_gcd_sum_remainder 7 6 (by decide)

#print axioms MetaMathlibExt.fixed_gcd_sum_remainder
