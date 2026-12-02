/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyComp

open WeierstrassCurve

#check @WeierstrassCurve.Isogeny.pullback_genericX
#check @WeierstrassCurve.Isogeny.pullback_genericY
#check @WeierstrassCurve.Isogeny.exists_valuationAtInfinity_pullback
#check @WeierstrassCurve.Isogeny.compOfNeZero
#check @WeierstrassCurve.Isogeny.comp
#check @WeierstrassCurve.Isogeny.comp_point
#check @WeierstrassCurve.Isogeny.comp_zero
#check @WeierstrassCurve.Isogeny.zero_comp
#check @WeierstrassCurve.Isogeny.id_comp
#check @WeierstrassCurve.Isogeny.comp_id
#check @WeierstrassCurve.Isogeny.valuationAtInfinity_smul_basis

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve F}
  [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- Composing with the zero isogeny on the right gives `0`. -/
example (ψ : Isogeny W₂ W₃) : ψ.comp (0 : Isogeny W₁ W₂) = 0 := by simp

/-- Composing the zero isogeny on the left gives `0`. -/
example (φ : Isogeny W₁ W₂) : (0 : Isogeny W₂ W₃).comp φ = 0 := by simp

/-- The identity is a two-sided unit for composition. -/
example (φ : Isogeny W₁ W₂) : ((Isogeny.id W₂).comp φ).comp (Isogeny.id W₁) = φ := by
  rw [Isogeny.id_comp, Isogeny.comp_id]

/-- The pullback of a function with a pole at the origin of `W₂` has a pole at the origin of
`W₁`. -/
example (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) (h : (Affine.baseChange W₂ F).FunctionField)
    (hh : 1 < W₂.valuationAtInfinity h) : 1 < W₁.valuationAtInfinity (φ.pullback hφ h) := by
  obtain ⟨e, he, hv⟩ := Isogeny.exists_valuationAtInfinity_pullback φ hφ
  rw [hv]
  exact one_lt_pow' hh he.ne'
