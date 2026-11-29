/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RatFuncRationalPlaces
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for the places of degree one of $K(x)$
-/

set_option autoImplicit false

@[expose] public section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField

/-- $\mathbb{F}_2(x)$ has $3$ places of degree one: $x$, $x + 1$ and the place at infinity. -/
example : {v : Place (ZMod 2) (RatFunc (ZMod 2)) | v.deg = 1}.ncard = 3 := by
  rw [ncard_places_deg_eq_one, Nat.card_zmod]

/-- Over any field, a place of degree one of $K(x)$ is the zero of some $x - a$ or the place at
infinity. -/
example {K : Type*} [Field K] [DecidableEq (RatFunc K)] {v : Place K (RatFunc K)}
    (hv : v.deg = 1) : (∃ a : K, v = placeOfPoint K a) ∨ v = placeInfty K :=
  eq_placeOfPoint_or_eq_placeInfty_of_deg_eq_one hv
