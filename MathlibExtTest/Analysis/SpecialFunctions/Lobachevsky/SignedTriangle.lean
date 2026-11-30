/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Lobachevsky.SignedTriangle

open Complex

namespace MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky.SignedTriangle

/-! Symmetries of the signed Lobachevsky triangle function. -/

example (a b c : ℂ) : lobachevskyTriangle c a b = lobachevskyTriangle a b c := by
  rw [← lobachevskyTriangle_cyclic, ← lobachevskyTriangle_cyclic]

example (a b c : ℂ) : lobachevskyTriangle b a c = -lobachevskyTriangle a b c := by
  rw [← lobachevskyTriangle_cyclic, lobachevskyTriangle_swap, lobachevskyTriangle_cyclic]

/-- Translating and scaling does not change it. -/
example (z : ℂ) : lobachevskyTriangle 3 5 (2 * z + 3) = lobachevskyTriangle 0 1 z := by
  have h := lobachevskyTriangle_similarity 2 3 0 1 z two_ne_zero
  norm_num at h
  exact h

/-! Collinear points. -/

example : lobachevskyTriangle 0 1 2 = 0 :=
  lobachevskyTriangle_eq_zero_of_twiceSignedArea_eq_zero (by simp [twiceSignedArea])

/-- Degenerate triangles with a repeated vertex are collinear too. -/
example (a c : ℂ) : lobachevskyTriangle a a c = 0 :=
  lobachevskyTriangle_eq_zero_of_twiceSignedArea_eq_zero (by simp [twiceSignedArea])

/-- `Л(arg z) = 0` for real `z`, including `z = 0`. -/
example : Real.lobachevsky (arg (-3 : ℂ)) = 0 := lobachevsky_arg_eq_zero_of_im_eq_zero (by simp)

attribute [local instance] Complex.finrank_real_complex_fact in
/-- The signed area of `(0, 1, i)` through Mathlib's area form. -/
example : Complex.orientation.areaForm (1 - 0) (I - 0) = 1 := by
  rw [← twiceSignedArea_eq_areaForm]
  simp [twiceSignedArea]

/-- Conjugating the third vertex changes the sign. -/
example (z : ℂ) : lobachevskyTriangle 0 1 (starRingEnd ℂ z) = -lobachevskyTriangle 0 1 z := by
  simpa using lobachevskyTriangle_conj 0 1 z

/-! Counterclockwise triangles: the triangle `0, 1, i` is counterclockwise. -/

example : IsCCW 0 1 I := by simp [IsCCW, twiceSignedArea]

example : lobachevskyTriangle 0 1 I =
    Real.lobachevsky (EuclideanGeometry.angle 1 0 I) +
      Real.lobachevsky (EuclideanGeometry.angle I 1 0) +
      Real.lobachevsky (EuclideanGeometry.angle 0 I 1) :=
  lobachevskyTriangle_eq_of_isCCW (by simp [IsCCW, twiceSignedArea])

example : ContinuousAt (fun c ↦ lobachevskyTriangle 0 1 c) I :=
  continuousAt_lobachevskyTriangle one_ne_zero I_ne_zero (by simp [Complex.ext_iff])

end MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky.SignedTriangle
