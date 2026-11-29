/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PoonenCurveBoundary
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the boundary points of Poonen's two quadrics
-/

set_option autoImplicit false

@[expose] public section

open MvPolynomial PoonenCurve

/-- Over $\mathbb{Q}$ with $c = 2$, at most $12$ common zeros of the quadrics have
$y_1y_2z = 0$. -/
example (a : ℚ) : {p : Projectivization ℚ (Fin 4 → ℚ) | (∀ i, eval p.rep (quadricsOdd 2 a i) = 0) ∧
    p.rep 1 * p.rep 2 * p.rep 3 = 0}.ncard ≤ 12 :=
  ncard_boundary_le_twelve two_ne_zero a
