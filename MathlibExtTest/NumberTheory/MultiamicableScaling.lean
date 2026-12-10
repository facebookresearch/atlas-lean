/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.MultiamicableScaling

open MathlibExt.NumberTheory.AmicableWanted

-- Scale two copies of 2 by 3; the ratios are both 4/3 and the divisor sum is 12.
example : ArithmeticFunction.sigma 1 6 = 12 := by
  have h := sigma_mul_eq_sum_of_sigma_div_eq 2 3 (fun _ => 2) (fun _ => 1)
    (by norm_num) (by intro _; norm_num) (by intro _; norm_num) (by intro _; decide) (by
      intro _
      norm_num [ArithmeticFunction.sigma_one_apply, Fin.sum_univ_two,
        show (2 : ℕ).divisors = {1, 2} by decide,
        show (3 : ℕ).divisors = {1, 3} by decide]) (0 : Fin 2)
  simpa only [Fin.sum_univ_two, Nat.reduceMul, Nat.reduceAdd] using h
