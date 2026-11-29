/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import
  MathlibExt.Algebra.Homology.ChevalleyEilenberg.CanonicalStableMatrixHeightCyclicNaturality
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.NormNum

/-!
# Actual colimit legs under stable CE comparison and height transport

The degree-one wedge of E01 at finite size 2 defines a real colimit element. Its comparison
with canonical stable CE and its height 2 lift both retain the off-diagonal entry 1. Changing
coefficients Q→ULift.{1}(Q) retains that value in the target coefficient world, while every
comparison map is the canonical one built from finite inclusions and colimit preservation.
No isomorphism, homology outcome, flatness or projectivity certificate is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg

namespace MathlibExtTest.StableCEComparisonHeight

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ
private abbrev X : M := Matrix.single 0 1 1
private abbrev w := exteriorPower.ιMulti ℚ 1 (fun _ : Fin 1 => X)
private def leg := colimit.ι (matrixComplexFunctor ℚ ℚ) 2
private def v := (leg.f 1).hom w
private def comparison := canonicalStableMatrixCEIso ℚ ℚ
private def stableRead (x : ⋀[ℚ]^1 (canonicalStableMatrixAlgebra ℚ ℚ)) : ℚ :=
  Matrix.Stable.entries ℚ ℚ (exteriorPower.oneEquiv ℚ _ x) 0 1

private theorem comparison_value : stableRead ((comparison.hom.f 1).hom v) = 1 := by
  have h := congrArg (fun f => (f.f 1).hom w)
    (colimitToCanonicalStableMatrixCE_ι ℚ ℚ 2)
  change (comparison.hom.f 1).hom v =
    ((canonicalStableMatrixCEInclusion ℚ ℚ 2).f 1).hom w at h
  rw [h]
  change stableRead (((nativeComplexMap ℚ M
    (canonicalStableMatrixLieInclusion ℚ ℚ 2)).f 1).hom w) = 1
  rw [nativeComplexMap_f]
  change Matrix.Stable.entries ℚ ℚ (exteriorPower.oneEquiv ℚ _
    (exteriorPower.map 1 (canonicalStableMatrixLieInclusion ℚ ℚ 2).toLinearMap w)) 0 1 = 1
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti]
  exact (Matrix.Stable.entries_ofFinite_fin ℚ ℚ 2 X (0 : Fin 2) (1 : Fin 2)).trans
    (by norm_num [X, Matrix.single_apply])

private def liftedLeg := colimit.ι (matrixComplexFunctorAtHeight.{0,0,2} ℚ ℚ) 2
private def liftedValue := (liftedLeg.f 1).hom (ULift.up w)
private def liftedComparison := canonicalStableMatrixCEIsoAtHeight.{0,0,2} ℚ ℚ
private theorem lifted_comparison_value :
    stableRead (((liftedComparison.hom.f 1).hom liftedValue).down) = 1 := by
  have h := congrArg (fun f => (f.f 1).hom (ULift.up w))
    (colimitToCanonicalStableMatrixCEAtHeight_ι.{0,0,2} ℚ ℚ 2)
  change (liftedComparison.hom.f 1).hom liftedValue =
    ((canonicalStableMatrixCEInclusionAtHeight.{0,0,2} ℚ ℚ 2).f 1).hom (ULift.up w) at h
  rw [h]
  have hx := nativeLiftedComplexMapAtHeight_f_up.{0,0,0,2} ℚ M
    (canonicalStableMatrixLieInclusion ℚ ℚ 2) 1 w
  change stableRead (((nativeLiftedComplexMapAtHeight.{0,0,0,2} ℚ M
    (canonicalStableMatrixLieInclusion ℚ ℚ 2)).f 1).hom (ULift.up w)).down = 1
  rw [hx]
  change Matrix.Stable.entries ℚ ℚ (exteriorPower.oneEquiv ℚ _
    (exteriorPower.map 1 (canonicalStableMatrixLieInclusion ℚ ℚ 2).toLinearMap w)) 0 1 = 1
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti]
  exact (Matrix.Stable.entries_ofFinite_fin ℚ ℚ 2 X (0 : Fin 2) (1 : Fin 2)).trans
    (by norm_num [X, Matrix.single_apply])

example : stableRead ((comparison.hom.f 1).hom v) = 1 := comparison_value
example : stableRead (((liftedComparison.hom.f 1).hom liftedValue).down) = 1 :=
  lifted_comparison_value
example : leg ≫ comparison.hom = canonicalStableMatrixCEInclusion ℚ ℚ 2 :=
  colimitToCanonicalStableMatrixCE_ι ℚ ℚ 2
example : liftedLeg ≫ liftedComparison.hom =
    canonicalStableMatrixCEInclusionAtHeight.{0,0,2} ℚ ℚ 2 :=
  colimitToCanonicalStableMatrixCEAtHeight_ι.{0,0,2} ℚ ℚ 2

private abbrev B := ULift.{1} ℚ
private def coefficient : ℚ →ₐ[ℚ] B :=
  (ULift.algEquiv (R := ℚ) (A := ℚ) : B ≃ₐ[ℚ] ℚ).symm.toAlgHom
private def coefficientMap := canonicalStableMatrixCoefficientCEMapAtHeight.{0,0,1,2}
  ℚ ℚ coefficient
private def sourceWedge := exteriorPower.ιMulti ℚ 1
  (fun _ : Fin 1 => canonicalStableMatrixInclusion ℚ ℚ 2 X)

example : Matrix.Stable.entries ℚ B (exteriorPower.oneEquiv ℚ _
    (((coefficientMap.f 1).hom (ULift.up sourceWedge)).down)) 0 1 = ULift.up (1 : ℚ) := by
  dsimp only [coefficientMap, sourceWedge]
  rw [canonicalStableMatrixCoefficientCEMapAtHeight_f_up]
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti]
  have h := congrArg (fun f => f X)
    (canonicalStableMatrixCoefficientLieHom_inclusion ℚ ℚ coefficient 2)
  rw [h]
  exact (Matrix.Stable.entries_ofFinite_fin ℚ B 2
    (Matrix.coefficientLieHom ℚ ℚ coefficient 2 X) (0 : Fin 2) (1 : Fin 2)).trans
      (by rw [Matrix.coefficientLieHom_apply_entry]; norm_num [coefficient, X, Matrix.single_apply])

example : HomologicalComplex.homologyMap
    (canonicalStableMatrixCEInclusionAtHeight.{0,0,2} ℚ ℚ 2) 1 ≫
    canonicalStableMatrixCyclicHomologyMapAtHeight.{0,0,2} ℚ ℚ 0 =
      matrixCyclicHomologyMapAtHeight.{0,0,2} ℚ ℚ 2 0 :=
  canonicalStableMatrixCyclicHomologyMapAtHeight_finite.{0,0,2} ℚ ℚ 2 0

end MathlibExtTest.StableCEComparisonHeight
