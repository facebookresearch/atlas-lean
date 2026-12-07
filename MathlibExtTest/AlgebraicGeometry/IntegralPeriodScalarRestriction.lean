/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntegralPeriodScalarRestriction

namespace MathlibExtTest.AlgebraicGeometry.IntegralPeriodScalarRestriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry MathlibExt.CategoryTheory
open AnalyticProperSmoothSources GeneralPadicCoefficientFields AnalyticTateAdicModels
open AnalyticProEtaleCoefficientSources AnalyticPeriodPullbackSources
open RingedComplexInverseImageSources
open NativeRingInverseImages RingedDerivedCoefficientOperations NativeRestrictionCohomologyMaps
open MathlibExt.AlgebraicGeometry.RelativeHigherPeriodAssociation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

variable (p : ℕ) [Fact p.Prime]

variable (K : BaseField p) (B : BaseRealization p K) (X Y : Over B.analytic) (f : X ⟶ Y)
  (PX : AnalyticProObjectSites.PointRealization p X.left)
  (PY : AnalyticProObjectSites.PointRealization p Y.left)
  [HasSheafify (proTopology p X.left PX) CommRingCat.{1}]
  [HasSheafify (proTopology p Y.left PY) CommRingCat.{1}]
  [(etaleInclusion p X.left).IsContinuous
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left) (proTopology p X.left PX)]
  [(etaleInclusion p Y.left).IsContinuous
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left) (proTopology p Y.left PY)]
  [((etaleInclusion p X.left).sheafPushforwardContinuous CommRingCat.{1}
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (proTopology p X.left PX)).IsRightAdjoint]
  [((etaleInclusion p Y.left).sheafPushforwardContinuous CommRingCat.{1}
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (proTopology p Y.left PY)).IsRightAdjoint]
  (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
  [E.functor.IsContinuous
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)]
  [(E.functor.sheafPushforwardContinuous CommRingCat.{1}
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)).IsRightAdjoint]
  [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
  [(Q.functor.sheafPushforwardContinuous CommRingCat.{1}
    (proTopology p Y.left PY) (proTopology p X.left PX)).IsRightAdjoint]
  (N : RingSquare
    (J₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p Y.left)
    (T₁ := AnalyticDiamondEtaleSites.analyticEtaleTopology p X.left)
    (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
    E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left))
variable (PS : PointProjectionSource p K B X Y f PX PY E Q N)
  [HasSheafify (proTopology p X.left PX) AddCommGrpCat.{1}]
  [(proTopology p X.left PX).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [EnoughInjectives (Modules (Zhat p X.left PX))]

local instance : (NativeRestrictionCohomologyMaps.restrictX
      (baseZ (p := p) (K := K) (B := B) (X := X) (Y := Y) (f := f)
        (PX := PX) (PY := PY) (E := E) (Q := Q))
      (Zhat p X.left PX)
      (baseZScalar (p := p) (K := K) (B := B) (X := X) (Y := Y) (f := f)
        (PX := PX) (PY := PY) (E := E) (Q := Q) (N := N) (PS := PS))).Additive := by
  unfold NativeRestrictionCohomologyMaps.restrictX NativeFilteredDeRhamOutputs.restrict
  infer_instance

private def UniquePostLift {D : Type*} [Category* D] {V W : D} (η : V ⟶ W) : Prop :=
  ∀ (Z : D) (g : Z ⟶ W), ∃! t : Z ⟶ V, t ≫ η = g

private theorem uniquePostLift_of_iso {D : Type*} [Category* D] {V W : D}
    (η : V ⟶ W) [IsIso η] : UniquePostLift η := by
  intro Z g
  refine ⟨g ≫ inv η, by simp, ?_⟩
  intro t ht
  rw [← ht]
  simp

-- Unique lifting through the actual derived comparison on every bounded-below complex.
example (h : RelativeScope p B X Y f) (K₀ : CochainComplex.Plus (Modules (Zhat p X.left PX))) :
    let F := (NativeRestrictionCohomologyMaps.restrictX
      (baseZ (p := p) (K := K) (B := B) (X := X) (Y := Y) (f := f)
        (PX := PX) (PY := PY) (E := E) (Q := Q))
      (Zhat p X.left PX)
      (baseZScalar (p := p) (K := K) (B := B) (X := X) (Y := Y) (f := f)
        (PX := PX) (PY := PY) (E := E) (Q := Q) (N := N) (PS := PS)))
    UniquePostLift (F.rightDerivedFunctorPlusUnit.app K₀) := by
  let witness := integralRestrictionExact p K B X Y f PX PY E Q N PS h
  exact @uniquePostLift_of_iso _ _ _ _ _ (witness.unitIso K₀)

end MathlibExtTest.AlgebraicGeometry.IntegralPeriodScalarRestriction
