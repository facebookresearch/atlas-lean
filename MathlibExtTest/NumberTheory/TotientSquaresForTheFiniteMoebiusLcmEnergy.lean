/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientSquaresForTheFiniteMoebiusLcmEnergy

import Mathlib

open Finset ArithmeticFunction

example :
    let t (n : ℕ) := ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
      (moebius i : ℚ) * moebius j / (i.lcm j : ℕ)
    79 / 210 ≤ t 9 :=
  (MetaMathlibExt.totient_squares_for_the_finite_moebius_lcm_energy.2.2.1 9 (by decide)).1
