/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourthPowerEulerBlocksOfTheConductorFourEightyCurve

import Mathlib

open Polynomial Finset

example :
    let tr (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - ((1 + (univ.filter
      (fun P : ZMod p × ZMod p ↦ P.2 ^ 2 = P.1 * (P.1 + 2) * (P.1 - 3))).card : ℕ) : ℤ)
    (tr 7, tr 11, tr 37, tr 41, tr 73) = (0, -4, 2, -6, 2) ∧
      (-((tr 7) ^ 2 - 2 * 7), -((tr 11) ^ 2 - 2 * 11)) = (14, 6) := by decide +kernel

open Classical in
example :
    let g := (Finset.univ.filter (fun i : Fin 8 ↦ IsSquare
      ((![1, -1, 41, -41, 73, -73, 2993, -2993] i : ℤ) : ℚ_[3]))).card
    g = 4 := by
  classical
  intro g
  have h := (MetaMathlibExt.fourth_power_euler_blocks_of_the_conductor_four_eighty_curve
    3 (by decide)).1
  have ns : ¬IsSquare (-1 : ZMod 3) := by decide +kernel
  change (g, _) = _ at h
  simpa [ns] using congrArg Prod.fst h
