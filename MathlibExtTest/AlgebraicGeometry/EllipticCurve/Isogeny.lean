/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny

open WeierstrassCurve

#check @WeierstrassCurve.IsIsogeny
#check @WeierstrassCurve.Isogeny
#check @WeierstrassCurve.Isogeny.ext
#check @WeierstrassCurve.Isogeny.zero
#check @WeierstrassCurve.Isogeny.zero_point
#check @WeierstrassCurve.Isogeny.id
#check @WeierstrassCurve.Isogeny.id_point
#check @WeierstrassCurve.Isogeny.zsmulPoint
#check @WeierstrassCurve.Isogeny.zsmul
#check @WeierstrassCurve.Isogeny.zsmul_point
#check @WeierstrassCurve.Isogeny.conjFunctionField
#check @WeierstrassCurve.Isogeny.valuationAtInfinity_conjFunctionField
#check @WeierstrassCurve.Isogeny.conjFunctionField_algebraMap_const
#check @WeierstrassCurve.Isogeny.conjPoint
#check @WeierstrassCurve.Isogeny.conj
#check @WeierstrassCurve.Isogeny.conj_zero
#check @WeierstrassCurve.Isogeny.conj_point
#check @WeierstrassCurve.valuation_map_polynomial
#check @WeierstrassCurve.of_C_eq_algebraMap

/-- The zero isogeny is encoded by the point at infinity. -/
example {F : Type*} [Field F] (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] :
    (0 : Isogeny W₁ W₂).point = 0 := rfl

/-- The identity of `y² + y = x³ - x` (Cremona `37a1`) over `ℚ` is an isogeny. -/
noncomputable example [(⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic] :
    Isogeny (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ) ⟨0, 0, 1, -1, 0⟩ :=
  Isogeny.id _

/-- Over an algebraically closed field of characteristic zero, `[2]` is an isogeny. -/
noncomputable example {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Isogeny W W :=
  Isogeny.zsmul W 2 (by norm_num)

/-- Conjugating the zero isogeny by a ring automorphism gives the zero isogeny. -/
example {F : Type*} [Field F] (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic]
    (σ : F ≃+* F) : (0 : Isogeny W₁ W₂).conj σ = 0 := Isogeny.conj_zero σ

/-- Conjugation preserves the valuation at infinity of a function. -/
example {F : Type*} [Field F] (W : WeierstrassCurve F) (σ : F ≃+* F)
    (f : W.toAffine.FunctionField) :
    (W.map σ.toRingHom).valuationAtInfinity (Isogeny.conjFunctionField W σ f) =
      W.valuationAtInfinity f :=
  Isogeny.valuationAtInfinity_conjFunctionField W σ f
