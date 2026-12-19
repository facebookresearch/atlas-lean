/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicSlopesInWeightsFourAndEightAtLevelFive

import Mathlib

open Polynomial

example :
    let U : Matrix (Fin 3) (Fin 3) ℚ := (1 / 26 : ℚ) •
      !![-114, 10, 1; 6250, -114, 25; 18000, 720, 384]
    U.charpoly = (X + 14) * (X ^ 2 - 20 * X + 24) ∧ U.trace = 6 := by
  intro U
  have h := MetaMathlibExt.dyadic_slopes_in_weights_four_and_eight_at_level_five.{0}
  exact ⟨(h.2 U (by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel)).2.1,
    by decide +kernel⟩
