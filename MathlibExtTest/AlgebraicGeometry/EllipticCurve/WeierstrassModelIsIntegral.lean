/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelIsIntegral

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelIsIntegral`. -/

namespace WeierstrassModelIsIntegralTest

open AlgebraicGeometry

#check @WeierstrassCurve.WeierstrassModel.isIntegral

/-- The instance is found by type class inference. -/
example {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K]
    [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]
    (M : E.WeierstrassModel R) : IsIntegral M.𝒲 :=
  inferInstance

end WeierstrassModelIsIntegralTest
