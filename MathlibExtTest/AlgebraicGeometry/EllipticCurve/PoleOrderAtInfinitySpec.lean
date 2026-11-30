/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinitySpec

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinitySpec`. -/

namespace PoleOrderAtInfinitySpecTest

#check @WeierstrassCurve.valuationAtInfinity_coordinateRing_spec

/-- The functions with a pole of order at most two at infinity are `F + F x`. -/
example {F : Type} [Field F] (W : WeierstrassCurve F) (f : W.toAffine.CoordinateRing)
    (h : W.valuationAtInfinity (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) ≤
      WithZero.exp 2) :
    ∃ r u : F, f = algebraMap F W.toAffine.CoordinateRing r +
      algebraMap F W.toAffine.CoordinateRing u * W.affineX :=
  (W.valuationAtInfinity_coordinateRing_spec.2.2.1 f).mp h

end PoleOrderAtInfinitySpecTest
