/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LargestDenominatorOfThePrimePowerCountThroughTenThousand

import Mathlib

open Finset

example :
    ((((100 : ℕ).primesLE ×ˢ Icc 2 13).filter (fun v ↦ v.1 ^ v.2 ≤ 10000)).image
      (fun v ↦ v.1 ^ v.2)).card = 51 :=
  MetaMathlibExt.largest_denominator_of_the_prime_power_count_through_ten_thousand.2.2
