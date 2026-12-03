/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyPullback

open WeierstrassCurve

#check @WeierstrassCurve.eval₂_polynomial_of_ne_zero
#check @WeierstrassCurve.coordinateRingEval
#check @WeierstrassCurve.coordinateRingEval_mk
#check @WeierstrassCurve.coordinateRingEval_of
#check @WeierstrassCurve.coordinateRingEval_root
#check @WeierstrassCurve.coordinateRingEval_mk_C_X
#check @WeierstrassCurve.coordinateRingEval_mk_Y
#check @WeierstrassCurve.coordinateRingEval_smul_basis
#check @WeierstrassCurve.coordinateRingEval_injective
#check @WeierstrassCurve.isTrivialOn_valuationAtInfinity
#check @WeierstrassCurve.Isogeny.point_ne_zero
#check @WeierstrassCurve.Isogeny.one_lt_valuationAtInfinity_xc
#check @WeierstrassCurve.Isogeny.pullback
#check @WeierstrassCurve.Isogeny.pullback_algebraMap
#check @WeierstrassCurve.Isogeny.map_pullback_genericPoint
#check @WeierstrassCurve.Isogeny.degree
#check @WeierstrassCurve.Isogeny.degree_zero
#check @WeierstrassCurve.Isogeny.degree_of_ne_zero
#check @WeierstrassCurve.Isogeny.id_ne_zero
#check @WeierstrassCurve.Isogeny.pullback_id
#check @WeierstrassCurve.Isogeny.degree_id
#check @WeierstrassCurve.Isogeny.zsmul_ne_zero
#check @WeierstrassCurve.Isogeny.pullback_zsmul
#check @WeierstrassCurve.Isogeny.degree_zsmul_le
#check @WeierstrassCurve.Isogeny.degree_zsmul

/-- The zero isogeny has degree `0`. -/
example {F : Type*} [Field F] (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] :
    (0 : Isogeny W₁ W₂).degree = 0 := Isogeny.degree_zero

/-- `y² + y = x³ - x` (Cremona `37a1`) is elliptic over `ℚ`: its discriminant is `37`. -/
instance : (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩

/-- The identity of `y² + y = x³ - x` (Cremona `37a1`) over `ℚ` has degree `1`. -/
example : (Isogeny.id (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ)).degree = 1 :=
  Isogeny.degree_id _

/-- Over an algebraically closed field of characteristic zero, `[2]` has degree at most `4`. -/
example {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    (Isogeny.zsmul W 2 (by norm_num)).degree ≤ 4 :=
  Isogeny.degree_zsmul_le W 2 _

/-- Over an algebraically closed field of characteristic zero, `[2]` has degree `4`. -/
example {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    (Isogeny.zsmul W 2 (by norm_num)).degree = 4 :=
  Isogeny.degree_zsmul W 2 _

/-- `[-3]` has degree `9` whenever `3 ≠ 0`. -/
example {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (h : ((-3 : ℤ) : F) ≠ 0) : (Isogeny.zsmul W (-3) h).degree = 9 :=
  Isogeny.degree_zsmul W (-3) h

/-- A function with a pole at the origin, here the coordinate `x`, is transcendental. -/
example {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    Transcendental F (Affine.genericX W F) :=
  have h := Isogeny.one_lt_valuationAtInfinity_xc (Isogeny.id_ne_zero W)
  Valuation.transcendental_of_ne_one F (v := W.valuationAtInfinity) _
    ((Valuation.ne_zero_iff _).mp (zero_lt_one.trans h).ne') h.ne'

/-- Bare `simp` evaluates `coordinateRingEval` at `x` and at `y`. -/
example {F L : Type*} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (Q : (Affine.baseChange W L).Point) (hQ : Q ≠ 0) :
    coordinateRingEval W Q hQ (Affine.CoordinateRing.mk (Affine.baseChange W F) (Polynomial.C
        Polynomial.X)) = Q.xc ∧
      coordinateRingEval W Q hQ (Affine.CoordinateRing.mk (Affine.baseChange W F) Polynomial.X) =
        Q.yc := by
  simp
