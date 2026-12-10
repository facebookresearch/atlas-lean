/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyFunctionFieldFinite

open WeierstrassCurve

/-- The identity isogeny gives a finite extension. -/
example {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    FiniteDimensional ((Isogeny.id W).pullback (Isogeny.id_ne_zero W)).fieldRange
      (Affine.baseChange W F).FunctionField :=
  Isogeny.finiteDimensional_fieldRange_pullback _
