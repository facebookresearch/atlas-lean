/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddHalfIntegralPellUnitCube

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example {K : Type*} [Field K] [CharZero K] (θ : K) (h : θ ^ 2 = 5) :
    ((1 + θ) / 2) ^ 3 = 2 + θ := by
  have H := odd_half_integral_pell_unit_cube (K := K) 5 1 1 (-1) (by decide) (by decide)
    (by decide) (Or.inr rfl) (by decide) θ (by simpa using h)
  norm_num at H; exact H
