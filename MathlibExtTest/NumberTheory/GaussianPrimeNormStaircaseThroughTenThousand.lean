/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianPrimeNormStaircaseThroughTenThousand

import Mathlib

example :
    let w (t : ℕ) := (if t = 2 then 1 else 0) + (if t.Prime ∧ t % 4 = 1 then 2 else 0) +
      (if t.sqrt ^ 2 = t ∧ t.sqrt.Prime ∧ t.sqrt % 4 = 3 then 1 else 0)
    let l := (List.range 10001).filter (fun t ↦ w t != 0)
    ((l.zip l.tail).filter fun v ↦ v.2 - v.1 == 68) = [(9533, 9601)] :=
  MetaMathlibExt.gaussian_prime_norm_staircase_through_ten_thousand.2.2.2.2.2.2
