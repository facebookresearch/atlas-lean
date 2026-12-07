/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalBisectorParametrization
import Mathlib.Tactic.NormNum

/-! # Both rational slopes for the parameter triple (2, 3, 1) -/

open MetaMathlibExt

example (c : ℚ) (hc : c = 1 ∨ c = -1) :
    (3 / 4 - c) ^ 2 * ((4 / 3) ^ 2 + 1) = (4 / 3 - c) ^ 2 * ((3 / 4) ^ 2 + 1) := by
  have h := bisector_equation_form_two 2 3 1 (by decide) (by decide) (by decide) c
  have hmem : c ∈ ({(((2 : ℚ) * 3 - 1 ^ 2) / ((2 + 3) * 1)),
      -(((2 : ℚ) + 3) * 1) / (2 * 3 - 1 ^ 2)} : Set ℚ) := by
    norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hc
  convert h hmem using 1 <;> norm_num
