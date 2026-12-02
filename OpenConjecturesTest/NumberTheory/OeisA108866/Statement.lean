/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA108866.Statement
import Mathlib.Tactic.NormNum

open OpenConjectures.NumberTheory.OeisA108866

/-- Literal sequence values detect indexing, coefficient and sign errors. -/
example : numeratorExpression 0 = 0 := by decide +kernel
example : numeratorExpression 4 = 61 / 6 := by norm_num [numeratorExpression, Finset.sum_range_succ]
example : (numeratorExpression 5).num = 50 := by
  norm_num [numeratorExpression, Finset.sum_range_succ]
  decide +kernel
example : (numeratorExpression 6).num = 137 := by
  norm_num [numeratorExpression, Finset.sum_range_succ]
  decide +kernel

/-- Source-domain instances exercise the claim and excluded boundaries. -/
example (h : numeratorPrimeCriterion) :
    (numeratorExpression 5).num ≡ 0 [ZMOD (25 : ℤ)] :=
  (h 5 (by decide +kernel)).mpr (by decide +kernel)
example : ¬ ((numeratorExpression 4).num ≡ 0 [ZMOD (16 : ℤ)]) := by decide +kernel
example : ¬ ((numeratorExpression 6).num ≡ 0 [ZMOD (36 : ℤ)]) := by decide +kernel
