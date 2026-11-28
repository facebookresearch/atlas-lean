/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeBaseChange
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeBaseChange`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace ProjectiveSchemeBaseChangeTest

#check @WeierstrassCurve.baseChange_toProjective_polynomial
#check @WeierstrassCurve.homogeneousCoordinateRingMap
#check @WeierstrassCurve.homogeneousCoordinateRingMap_mk
#check @WeierstrassCurve.homogeneousCoordinateRingMap_projectiveCoordinate
#check @WeierstrassCurve.homogeneousCoordinateRingMap_algebraMap
#check @WeierstrassCurve.projectiveGradingMap
#check @WeierstrassCurve.projectiveGradingMap_apply
#check @WeierstrassCurve.projectiveCoordinate_mem_irrelevant
#check @WeierstrassCurve.irrelevant_le_map_projectiveGradingMap
#check @WeierstrassCurve.affineCoordinateRingMap
#check @WeierstrassCurve.affineCoordinateRingMap_affineX
#check @WeierstrassCurve.affineCoordinateRingMap_affineY
#check @WeierstrassCurve.affineCoordinateRingMap_algebraMap
#check @WeierstrassCurve.affineCoordinateRingToTensor
#check @WeierstrassCurve.affineCoordinateRingToTensor_algebraMap
#check @WeierstrassCurve.affineCoordinateRingToTensor_affineX
#check @WeierstrassCurve.affineCoordinateRingToTensor_affineY
#check @WeierstrassCurve.isPushout_affineCoordinateRing
#check @WeierstrassCurve.coordinateRingAtInfinityMap
#check @WeierstrassCurve.coordinateRingAtInfinityMap_mk
#check @WeierstrassCurve.tensorCoordinateRingAtInfinityEquiv_one_tmul
#check @WeierstrassCurve.isPushout_coordinateRingAtInfinity
#check @WeierstrassCurve.dehomogenizeZ_comp_homogeneousCoordinateRingMap
#check @WeierstrassCurve.homogeneousToAtInfinity_comp_homogeneousCoordinateRingMap
#check @WeierstrassCurve.projectiveGradingMap_projectiveCoordinate
#check @WeierstrassCurve.awayZRingEquiv_congr_map
#check @WeierstrassCurve.awayYRingEquiv_congr_map
#check @WeierstrassCurve.isPushout_awayZ
#check @WeierstrassCurve.isPushout_awayY
#check @WeierstrassCurve.projectiveSchemeMap
#check @WeierstrassCurve.isPullback_projectiveSchemeMap
#check @WeierstrassCurve.affineChart_projectiveSchemeMap
#check @WeierstrassCurve.evalAtInfinity_coordinateRingAtInfinityMap
#check @WeierstrassCurve.zeroSection_projectiveSchemeMap
#check @WeierstrassCurve.baseChangeIso
#check @WeierstrassCurve.baseChangeIso_hom_fst
#check @WeierstrassCurve.baseChangeIso_hom_snd
#check @WeierstrassCurve.zeroSection_baseChangeIso_hom
#check @WeierstrassCurve.affineChart_baseChangeIso_hom
#check @WeierstrassCurve.geometricallyIntegral_projectiveSchemeToSpec
#check @WeierstrassCurve.geometricallyIrreducible_projectiveSchemeToSpec
#check @WeierstrassCurve.geometricallyReduced_projectiveSchemeToSpec

/-- The curve `y² + y = x³ - x` over `ℤ`. -/
abbrev E : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩

/-- Its base change to `ℚ` is the fibre product with `Spec ℚ → Spec ℤ`. -/
noncomputable example : (E.baseChange ℚ).ProjectiveScheme ≅
    pullback E.projectiveSchemeToSpec (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) :=
  E.baseChangeIso ℚ

example : IsPullback (E.projectiveSchemeMap ℚ) (E.baseChange ℚ).projectiveSchemeToSpec
    E.projectiveSchemeToSpec (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) :=
  E.isPullback_projectiveSchemeMap ℚ

/-- The projective scheme of `E` over `ℤ` is geometrically integral over `Spec ℤ`. -/
example : GeometricallyIntegral E.projectiveSchemeToSpec := inferInstance

example : GeometricallyIrreducible E.projectiveSchemeToSpec := inferInstance

example : GeometricallyReduced E.projectiveSchemeToSpec := inferInstance

/-- The cuspidal cubic `y² = x³` over `ℚ` (discriminant `0`) is geometrically integral too. -/
example : GeometricallyIntegral (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℚ).projectiveSchemeToSpec :=
  inferInstance

/-- The generic fibre over a discrete valuation ring `R` with fraction field `K`. -/
noncomputable example {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve R) :
    pullback W.projectiveSchemeToSpec (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅
      (W.baseChange K).ProjectiveScheme :=
  (W.baseChangeIso K).symm

/-- The zero section of the base change corresponds to the base change of the zero section. -/
example : (E.baseChange ℚ).zeroSection ≫ E.projectiveSchemeMap ℚ =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ E.zeroSection :=
  E.zeroSection_projectiveSchemeMap ℚ

end ProjectiveSchemeBaseChangeTest
