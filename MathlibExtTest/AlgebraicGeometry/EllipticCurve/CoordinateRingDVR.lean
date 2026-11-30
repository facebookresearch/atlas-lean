/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.CoordinateRingDVR

open WeierstrassCurve

/-- The local ring at a nonzero prime is a discrete valuation ring. -/
example {F : Type*} [Field F] [IsAlgClosed F] (W : Affine F) [W.IsElliptic]
    {P : Ideal W.CoordinateRing} (hP : P ≠ ⊥) [P.IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  Affine.CoordinateRing.isDiscreteValuationRing_localization hP
