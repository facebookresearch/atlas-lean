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
  (map_ringEquiv_properties W σ).2.2

/-- The `j`-invariant of the conjugate curve is the conjugate `j`-invariant. -/
example {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : F ≃+* F) : (W.map (σ : F →+* F)).j = σ W.j :=
  (map_ringEquiv_properties W σ).2.1

/-- Every point of the conjugate curve is the conjugate of a point. -/
example {F F' : Type*} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    (W : WeierstrassCurve F) [W.IsElliptic] (σ : F ≃+* F')
    (Q : (W.map (σ : F →+* F')).toAffine.Point) : ∃ P, mapPoint (σ : F →+* F') P = Q :=
  (map_ringEquiv_properties W σ).2.2.2 Q
