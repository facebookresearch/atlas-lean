/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.JordanDivisorSum

example (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, ArithmeticFunction.jordanTotient 0 d = 1 := by
  simpa only [pow_zero] using ArithmeticFunction.sum_jordanTotient_divisors 0 hn

#print axioms ArithmeticFunction.sum_jordanTotient_divisors
