/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil

import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.MordellWeil

open WeierstrassCurve

/-- The test curve `y² = x³ - x` over `ℚ`. -/
def curve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    isUnit_iff_ne_zero]

-- Mordell–Weil applies to the concrete curve `y² = x³ - x` over `ℚ`.
example : AddGroup.FG (WeierstrassCurve.Projective.Point curve) :=
  MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted.mordellWeil curve

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.MordellWeil
