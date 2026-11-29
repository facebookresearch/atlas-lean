/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyDegree

open WeierstrassCurve

#check @WeierstrassCurve.Isogeny.comp_ne_zero
#check @WeierstrassCurve.Isogeny.pullback_comp
#check @WeierstrassCurve.Isogeny.degree_comp

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve F}
  [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- Composing with the identity leaves the degree unchanged, consistently with `degree_id`. -/
example (φ : Isogeny W₁ W₂) : ((Isogeny.id W₂).comp φ).degree = φ.degree := by
  rw [Isogeny.degree_comp, Isogeny.degree_id, one_mul]

/-- A composite with a zero factor has degree `0`. -/
example (ψ : Isogeny W₂ W₃) : (ψ.comp (0 : Isogeny W₁ W₂)).degree = 0 := by
  rw [Isogeny.degree_comp, Isogeny.degree_zero, mul_zero]

/-- Over an algebraically closed field of characteristic zero, `[2] ∘ [2]` has degree at most
`16`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K] (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ((Isogeny.zsmul W 2 (by norm_num)).comp (Isogeny.zsmul W 2 (by norm_num))).degree ≤ 16 := by
  rw [Isogeny.degree_comp]
  have h := Isogeny.degree_zsmul_le W 2 (by norm_num)
  calc _ ≤ 4 * 4 := Nat.mul_le_mul h h
    _ = 16 := by norm_num
