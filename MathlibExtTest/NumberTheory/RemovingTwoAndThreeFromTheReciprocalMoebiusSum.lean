/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RemovingTwoAndThreeFromTheReciprocalMoebiusSum

import Mathlib

open Finset ArithmeticFunction

example : (∑ d ∈ Icc 1 36, if d.Coprime 6 then (moebius d : ℚ) / d else 0) =
    9901267787 / 33426748355 :=
  MetaMathlibExt.removing_two_and_three_from_the_reciprocal_moebius_sum.2.2.2.2.2.1
