/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.MapRingEquiv

open WeierstrassCurve

/-- Conjugating by a field isomorphism gives a bijection of points. -/
example {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    (W : WeierstrassCurve F) [W.IsElliptic] (σ : F ≃+* F') :
    Function.Bijective (mapPoint (σ : F →+* F') (W₀ := W)) :=
  (isElliptic_map_and_j_map_and_mapPoint_bijective W σ).2.2

/-- The `j`-invariant of the conjugate curve is the conjugate `j`-invariant. -/
example {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : F ≃+* F) : (W.map (σ : F →+* F)).j = σ W.j :=
  (isElliptic_map_and_j_map_and_mapPoint_bijective W σ).2.1

/-- Every point of the conjugate curve is the conjugate of a point. -/
example {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    (W : WeierstrassCurve F) [W.IsElliptic] (σ : F ≃+* F')
    (Q : (W.map (σ : F →+* F')).toAffine.Point) : ∃ P, mapPoint (σ : F →+* F') P = Q :=
  (isElliptic_map_and_j_map_and_mapPoint_bijective W σ).2.2.2 Q

/-- Surjectivity holds for any Weierstrass curve, elliptic or not. -/
example {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    (W : WeierstrassCurve F) (σ : F ≃+* F') :
    Function.Surjective (mapPoint (σ : F →+* F') (W₀ := W)) :=
  mapPoint_surjective W σ

/-- The group isomorphism agrees with `mapPoint` and is additive. -/
example {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    (W : WeierstrassCurve F) (σ : F ≃+* F') (P Q : W.toAffine.Point) :
    mapPointEquiv W σ (P + Q) = mapPoint (σ : F →+* F') P + mapPoint (σ : F →+* F') Q := by
  simp
