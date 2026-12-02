/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Curve.OrdEqCount

open AlgebraicCurve IsDedekindDomain

/-- The order of a nonzero function at a height-one prime of a Dedekind domain is its exponent in
the principal fractional ideal. -/
example {K F R : Type*} [Field K] [Field F] [Algebra K F] [CommRing R] [IsDedekindDomain R]
    [Algebra R F] [IsFractionRing R F] [Algebra K R] [IsScalarTower K R F] (w : HeightOneSpectrum R)
    {f : F} (hf : f ≠ 0) :
    (Place.ofHeightOneSpectrum (K := K) w).ord f =
      FractionalIdeal.count F w (FractionalIdeal.spanSingleton (nonZeroDivisors R) f) :=
  Place.ord_ofHeightOneSpectrum_eq_count w hf
