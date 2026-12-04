/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

/-! Tests for `MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.BaseChange`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace ProjBaseChangeTest

#check @CommRingCat.isPushout_of_inverse
#check @HomogeneousLocalization.Away.congr
#check @HomogeneousLocalization.Away.congr_mk
#check @HomogeneousLocalization.Away.congr_fromZeroRingHom
#check @AlgebraicGeometry.Proj.awayι_congr
#check @AlgebraicGeometry.Proj.isPullback_awayι_map
#check @AlgebraicGeometry.Proj.awayι_toSpecZero_algebraMap
#check @AlgebraicGeometry.Proj.isPullback_map_of_isPushout
#check @AlgebraicGeometry.Proj.isPushout_away_of_ringEquiv

/-- The tautological pushout `ℤ → ℚ`, `ℤ → ℤ`, `ℚ = ℚ ⊗ ℤ`. -/
example : IsPushout (CommRingCat.ofHom (algebraMap ℤ ℚ)) (CommRingCat.ofHom (algebraMap ℤ ℤ))
    (CommRingCat.ofHom (RingHom.id ℚ)) (CommRingCat.ofHom (algebraMap ℤ ℚ)) :=
  CommRingCat.isPushout_of_inverse (RingHom.id ℚ) (algebraMap ℤ ℚ) (by ext; simp)
    Algebra.TensorProduct.includeLeftRingHom (by ext; simp)
    (by ext; simp)
    (fun g hS _ => by simpa using hS)

end ProjBaseChangeTest
