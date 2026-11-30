/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PoonenCurveFunctionFieldEven

/-!
# Tests for the Artin–Schreier data of the function field of Poonen's curve $X$
-/

set_option autoImplicit false

@[expose] public section

open PoonenCurve

/-- In characteristic $2$, with $a \ne 0$, the sum $1/y^2 + 1/(a + y)^2$ (here with $c = 0$) is
not of the form $w^2 + w$. -/
example {K : Type*} [Field K] (hK : ringChar K = 2) {a : K} (ha : a ≠ 0) :
    ¬ ∃ w : RatFunc K, w ^ 2 + w = (RatFunc.C 0 + 1 / RatFunc.X ^ 2) +
      (RatFunc.C 0 + 1 / (RatFunc.C a + RatFunc.X) ^ 2) :=
  (not_exists_sq_add_self_ratFunc_even hK 0 ha).2.2

/-- The first clause holds for every $c$: $c + 1/y^2$ is never of the form $w^2 + w$. -/
example {K : Type*} [Field K] (hK : ringChar K = 2) (c : K) :
    ¬ ∃ w : RatFunc K, w ^ 2 + w = RatFunc.C c + 1 / RatFunc.X ^ 2 :=
  (not_exists_sq_add_self_ratFunc_even hK c one_ne_zero).1
