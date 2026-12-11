/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliAdamsKummer

open MetaMathlibExt

-- The divided index may itself be a multiple of the modulus prime.
example : (5 : ℤ) ∣ (bernoulli 10).num :=
  adams_prime_pow_dvd_bernoulli_num (p := 5) (k := 10) (e := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide)

example : (5 : ℤ) ∣ (bernoulli 10 / 10 - bernoulli 2 / 2).num :=
  kummer_dvd_divided_bernoulli_difference (p := 5) (m := 10) (n := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
