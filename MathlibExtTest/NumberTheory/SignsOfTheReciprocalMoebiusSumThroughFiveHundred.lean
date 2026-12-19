/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignsOfTheReciprocalMoebiusSumThroughFiveHundred

import Mathlib

open Finset ArithmeticFunction

example : ∀ n ∈ Icc 1 500, (∑ d ∈ Icc 1 n, (moebius d : ℚ) / d) ≠ 0 :=
  MetaMathlibExt.signs_of_the_reciprocal_moebius_sum_through_five_hundred.1.2.2.1
