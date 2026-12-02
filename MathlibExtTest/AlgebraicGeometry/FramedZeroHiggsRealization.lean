/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FramedZeroHiggsRealization

/-! Transport the Higgs data back to the original sections and framing using the inverse
comparison, not just the forward normalization in the specification. -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeFramedLambdaFamilies RelativeLambdaPullbackSystems RelativeDeRhamDifferential
open AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems PolarizedHiggsStability BettiCharacteristicClasses
open RationalChernZeroHiggsBundles
open GeneralLinearFrameSchemes HodgeModuliSchemes FixedParameterLambdaModuli

open AlgebraicLambdaConnections

open RelativeDifferentialForms LineBundleTaskContracts
open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

section

variable (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (_projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (_rank : 0 < n)
    (H : LineBundle X.left) (_ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)
    (S : ComplexScheme) (E : FixedFamily X x n P V d H D Q T.toProjectiveBundleTheory F 0 S)

local notation "Z" => zeroHiggsRealization X d _projective x n _rank H _ample P PC V F D Q T S E

example :
    (Scheme.Modules.pullback (framingSection X S x).left).map (Z).bundle.inv ≫ E.val.frame.hom =
      (Z).higgs.frame.hom := by
  rw [← (Z).frame, ← Category.assoc, ← Functor.map_comp, (Z).bundle.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

example (U : (prod X S).left.Opens) (s : E.val.connection.object.val.obj (Opposite.op U)) :
    ((tensorMap (Z).bundle.inv (𝟙 (forms (projection X S) 1))).val.app (Opposite.op U)).hom
      (((Z).higgs.theta.val.app (Opposite.op U)).hom
        (((Z).bundle.hom.val.app (Opposite.op U)).hom s)) = E.val.connection.nabla0 U s := by
  rw [← (Z).operator U s]
  have h : tensorMap (Z).bundle.hom (𝟙 (forms (projection X S) 1)) ≫
      tensorMap (Z).bundle.inv (𝟙 (forms (projection X S) 1)) = 𝟙 _ := by
    rw [← tensorMap_comp, (Z).bundle.hom_inv_id, Category.id_comp, tensorMap_id]
  change (((tensorMap (Z).bundle.hom (𝟙 (forms (projection X S) 1)) ≫
    tensorMap (Z).bundle.inv (𝟙 (forms (projection X S) 1))).val.app (Opposite.op U)).hom _) = _
  rw [h]
  rfl

end
