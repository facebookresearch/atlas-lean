/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeakMordellWeil

import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.WeakMordellWeil

/-- The test curve `y² = x³ - x` over `ℚ`. -/
def curve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    isUnit_iff_ne_zero]

-- Weak Mordell–Weil: the quotient of `E(ℚ)` by `2E(ℚ)` is finite for this curve.
example : Finite (WeierstrassCurve.Projective.Point curve ⧸
    (zsmulAddGroupHom (α := WeierstrassCurve.Projective.Point curve) 2).range) :=
  MathlibExt.NumberTheory.WeakMordellWeilWanted.weakMordellWeil curve 2 le_rfl

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.WeakMordellWeil
