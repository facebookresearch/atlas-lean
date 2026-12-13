/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoSurvivingPrimePowerRootBranchesOfLehmersPolynomial

import Mathlib

open MetaMathlibExt

example (x : ℤ) (h : 1332031009 ∣
    x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1) :
    x % 1332031009 = 1254816402 ∨ x % 1332031009 = 548864036 := by
  have z := two_surviving_prime_power_root_branches_of_lehmers_polynomial.2.2.2.1 x
  exact z.2.1.mp h
