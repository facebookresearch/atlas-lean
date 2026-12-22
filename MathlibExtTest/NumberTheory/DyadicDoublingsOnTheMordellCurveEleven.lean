/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicDoublingsOnTheMordellCurveEleven

open MetaMathlibExt WeierstrassCurve.Affine

example : let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,0,11⟩
    ∃ h : E.Nonsingular (-7/4) (19/8), ¬IsOfFinAddOrder (Point.some _ _ h) := by
  obtain ⟨h,_,H,_,_⟩ :=
    the_dyadic_denominators_of_a_doubling_orbit_on_the_mordell_curve_of_constant_eleven
  exact ⟨h,H⟩
