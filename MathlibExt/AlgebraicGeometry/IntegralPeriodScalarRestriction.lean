/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeHigherPeriodAssociation
public import MathlibExt.CategoryTheory.SheafModuleScalarRestriction

/-! # The derived unit for integral period scalar restriction -/

public noncomputable section
namespace WantedExt.AlgebraicGeometry.RelativeHigherPeriodAssociation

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

-- Retain the named geometric hypothesis of the original interface.
set_option linter.unusedVariables false in
/-- **Restriction of scalars to the inverse image of $\hat{\mathbb{Z}}_p$ is exact.** Let
$f : X \to Y$ be a proper smooth morphism of smooth, locally Noetherian analytic spaces over the
base realization $B$ of $K$ (`RelativeScope`), with the given period, base-change, point-projection,
local-system and relative de Rham data of $f$, the given data `H` associating the integral local
system $L$ on $X$ with a filtered vector bundle with connection (`BaseData`), and the standing
technical hypotheses on the sheaf and module categories involved (such as the existence of
sheafifications, enough injectives, the existence of adjoints and the exactness of module pullbacks
along units to inverse-image rings). Then restriction of scalars from $\hat{\mathbb{Z}}_p$-modules
on $X$ to modules over the inverse image $f^{-1}\hat{\mathbb{Z}}_p$ of $\hat{\mathbb{Z}}_p$ on $Y$,
along the scalar map $f^{-1}\hat{\mathbb{Z}}_p \to \hat{\mathbb{Z}}_p$, is exact in the sense of
`ExactCochainUnit`: for every bounded-below complex $C^\bullet$, the canonical map from its termwise
restriction to its right derived restriction is an isomorphism. -/
public theorem integralRestrictionExact (h : RelativeScope p B X Y f) :
    ExactCochainUnit (NativeRestrictionCohomologyMaps.restrictX
      (baseZ (p := p) (K := K) (B := B) (X := X) (Y := Y) (f := f)
        (PX := PX) (PY := PY) (E := E) (Q := Q))
      (Zhat p X.left PX)
      (baseZScalar (p := p) (K := K) (B := B) (X := X) (Y := Y) (f := f)
        (PX := PX) (PY := PY) (E := E) (Q := Q) (N := N) (PS := PS))) := by
  exact SheafModuleScalarRestriction.exactCochainUnitRestrictScalars _

end WantedExt.AlgebraicGeometry.RelativeHigherPeriodAssociation
