/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldBaseChange

open WeierstrassCurve

/-- Base change preserves the valuation at infinity of `x`. -/
example {F L : Type*} [Field F] [Field L] (W : WeierstrassCurve F) (f : F →+* L)
    (g : W.toAffine.FunctionField) (hg : 1 < W.valuationAtInfinity g) :
    1 < (W.map f).valuationAtInfinity (W.mapFunctionField f g) := by
  rwa [valuationAtInfinity_mapFunctionField]
