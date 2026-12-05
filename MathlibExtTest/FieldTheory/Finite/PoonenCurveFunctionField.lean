/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PoonenCurveFunctionField
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the radicands of the function field of Poonen's curve $X$
-/

set_option autoImplicit false

@[expose] public section

open PoonenCurve

/-- Over $\mathbb{Q}$, with $c = 3$ and $a = 1$, the product of the two radicands is not a square
in $\mathbb{Q}(x)$. -/
example : ¬ IsSquare (RatFunc.C 3 * (RatFunc.X ^ 2 - 1) *
    (RatFunc.C 3 * ((RatFunc.C (1 / 2) - RatFunc.X) ^ 2 - 1)) : RatFunc ℚ) :=
  (not_isSquare_ratFunc_odd (by rw [ringChar.eq_zero]; norm_num) (by norm_num)
    (by norm_num)).2.2

/-- The case $a = -4$, where the radicands share the root $-1$: still no square. -/
example : ¬ IsSquare (RatFunc.C 3 * (RatFunc.X ^ 2 - 1) *
    (RatFunc.C 3 * ((RatFunc.C (-4 / 2) - RatFunc.X) ^ 2 - 1)) : RatFunc ℚ) :=
  (not_isSquare_ratFunc_odd (by rw [ringChar.eq_zero]; norm_num) (by norm_num)
    (by norm_num)).2.2
