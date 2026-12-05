/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Operator.ScalarCompacts
public import Mathlib.Tactic.NormNum

/-!
# Scalar compacts: actual coordinate projection and inherited norm

These consumers use the public compact ideal and its registered C-star
instance on lp(ℕ,ℂ,2). The first coordinate projection fixes its nonzero
unit coordinate vector and has operator norm one.
-/

noncomputable section
open scoped InnerProductSpace
open ScalarHilbertCompacts

namespace MathlibExtTest.ScalarCompactsCoordinates

example : NonUnitalCStarAlgebra Algebra := inferInstance

example : OneDimensionalProjection := coordinateProjection 0

example : IsStarProjection (coordinateProjection 0).value :=
  (coordinateProjection 0).projection

example :
    Module.finrank ℂ
      (LinearMap.range
        ((coordinateProjection 0).value : Hilbert →L[ℂ] Hilbert).toLinearMap) = 1 :=
  (coordinateProjection 0).finrank_range

example :
    ((coordinateProjection 0).value : Hilbert →L[ℂ] Hilbert) (basisVector 0) =
      basisVector 0 := by
  rw [coordinateProjection_apply, inner_self_eq_norm_sq_to_K, norm_basisVector]
  norm_num

example : ‖basisVector 0‖ = 1 := norm_basisVector 0

example : basisVector 0 ≠ 0 := by
  intro h
  have hnorm := norm_basisVector 0
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

example : ‖((coordinateProjection 0).value : Hilbert →L[ℂ] Hilbert)‖ = 1 := by
  simp [coordinateProjection]

example : ‖(coordinateProjection 0).value‖ = 1 := by
  change ‖((coordinateProjection 0).value : Hilbert →L[ℂ] Hilbert)‖ = 1
  simp [coordinateProjection]

end MathlibExtTest.ScalarCompactsCoordinates
