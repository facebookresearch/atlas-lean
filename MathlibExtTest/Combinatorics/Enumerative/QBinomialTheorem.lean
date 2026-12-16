/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.QBinomialTheorem

open Finset MathlibExt

-- An empty product leaves just the coefficient of degree zero.
example {R : Type*} [CommSemiring R] (q x : R) :
    ∑ k ∈ range 1, x ^ k * q ^ (k.choose 2) * gaussBinom q 0 k = 1 := by
  simpa only [prod_range_zero] using (prod_one_add_mul_pow_eq_sum_gaussBinom q x 0).symm

-- At q = -1 the linear term vanishes; the identity does not require division by 1 - q².
example {R : Type*} [CommRing R] (x : R) :
    ∑ k ∈ range 3, x ^ k * (-1 : R) ^ (k.choose 2) * gaussBinom (-1) 2 k = 1 - x ^ 2 := by
  rw [← prod_one_add_mul_pow_eq_sum_gaussBinom]
  simp only [prod_range_succ, prod_range_zero, pow_zero, pow_one, mul_one, one_mul]
  ring

-- The k = 2 coefficient in degree three carries a nontrivial power of q.
example :
    ∑ k ∈ range 4, (3 : ℤ) ^ k * (2 : ℤ) ^ (k.choose 2) * gaussBinom (2 : ℤ) 3 k = 364 := by
  rw [← prod_one_add_mul_pow_eq_sum_gaussBinom]
  decide
