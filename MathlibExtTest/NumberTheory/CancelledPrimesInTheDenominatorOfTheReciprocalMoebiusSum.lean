/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CancelledPrimesInTheDenominatorOfTheReciprocalMoebiusSum

import Mathlib

open Finset ArithmeticFunction

example : (∑ k ∈ Icc 1 13, (moebius k : ℚ) / k) = -2323/30030 :=
  MetaMathlibExt.cancelled_primes_in_the_denominator_of_the_reciprocal_moebius_sum.2
