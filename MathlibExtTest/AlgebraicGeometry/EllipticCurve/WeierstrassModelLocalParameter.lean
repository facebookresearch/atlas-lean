/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelLocalParameter

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelLocalParameter`. -/

open AlgebraicGeometry CategoryTheory

namespace WeierstrassModelLocalParameterTest

#check @WeierstrassCurve.WeierstrassModel.identityPoint
#check @WeierstrassCurve.WeierstrassModel.restrictIdentity
#check @WeierstrassCurve.WeierstrassModel.exists_unit_leadingCoeff_of_span_eq
#check @WeierstrassCurve.WeierstrassModel.leadingCoeff_cube_eq_sq_iff_of_span_eq

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic] (M : E.WeierstrassModel R)

/-- With the same local parameter twice, the unit is `1` up to the cancellation in the domain:
the leading coefficients agree. -/
example {t a b : M.𝒲.presheaf.stalk M.identityPoint}
    (ht : Ideal.span {t} = RingHom.ker M.restrictIdentity)
    {x y : FractionRing (M.𝒲.presheaf.stalk M.identityPoint)}
    (hx : algebraMap _ _ t ^ 2 * x = algebraMap _ _ a)
    (hy : algebraMap _ _ t ^ 3 * y = algebraMap _ _ b) :
    M.restrictIdentity a ^ 3 = M.restrictIdentity b ^ 2 ↔
      M.restrictIdentity a ^ 3 = M.restrictIdentity b ^ 2 :=
  M.leadingCoeff_cube_eq_sq_iff_of_span_eq ht ht hx hy hx hy

/-- The restriction along the identity section sends `1` to `1`. -/
example : M.restrictIdentity 1 = 1 := map_one _

end WeierstrassModelLocalParameterTest
