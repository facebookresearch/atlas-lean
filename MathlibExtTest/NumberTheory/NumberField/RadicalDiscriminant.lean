/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.RadicalDiscriminant
import Mathlib.Tactic.NormNum

open Polynomial

example {K : Type*} [Field K] [Algebra ℚ K] (B : PowerBasis ℚ K)
    (h : minpoly ℚ B.gen = X ^ 3 - C 2) : Algebra.discr ℚ B.basis = -108 := by
  rw [Algebra.discr_powerBasis_radical B (by decide : 0 < 3) h]
  norm_num
