/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisInvariants
public import Mathlib.FieldTheory.Perfect

@[expose] public section

namespace MetaMathlibExt.PointGaloisInvariantsTest

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

/-- A point over the algebraic closure fixed by every automorphism comes from a point
over `K`. -/
example {K : Type*} [Field K] [PerfectField K] [DecidableEq K]
    [DecidableEq (AlgebraicClosure K)] (W' : Affine K)
    (P : (W'⁄(AlgebraicClosure K)).Point)
    (hP : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ • P = P) :
    ∃ Q : (W'⁄K).Point, Point.baseChange K (AlgebraicClosure K) Q = P := by
  have hmem : P ∈ MulAction.fixedPoints (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (W'⁄(AlgebraicClosure K)).Point := MulAction.mem_fixedPoints.mpr hP
  rw [← Point.range_baseChange_eq_fixedPoints W'] at hmem
  exact hmem

/-- The image of a point over `K` is fixed by every automorphism. -/
example {K : Type*} [Field K] [PerfectField K] [DecidableEq K]
    [DecidableEq (AlgebraicClosure K)] (W' : Affine K) (Q : (W'⁄K).Point)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    σ • Point.baseChange K (AlgebraicClosure K) Q =
      Point.baseChange K (AlgebraicClosure K) Q := by
  have hmem : Point.baseChange K (AlgebraicClosure K) Q ∈
      MulAction.fixedPoints (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
        (W'⁄(AlgebraicClosure K)).Point := by
    rw [← Point.range_baseChange_eq_fixedPoints W']
    exact ⟨Q, rfl⟩
  exact MulAction.mem_fixedPoints.mp hmem σ

/-- Higher-universe consumer. -/
theorem range_baseChange_eq_fixedPoints_universe.{u} {K : Type u} [Field K]
    [PerfectField K] [DecidableEq K] [DecidableEq (AlgebraicClosure K)] (W' : Affine K) :
    Set.range (Point.baseChange (W' := W') K (AlgebraicClosure K)) =
      MulAction.fixedPoints (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
        (W'⁄(AlgebraicClosure K)).Point :=
  Point.range_baseChange_eq_fixedPoints W'

/-- Over `ℚ`, which is perfect, for the curve `W` given as a `WeierstrassCurve ℚ`. -/
example [DecidableEq (AlgebraicClosure ℚ)] (W : WeierstrassCurve ℚ) :
    Set.range (Point.baseChange (W' := W.toAffine) ℚ (AlgebraicClosure ℚ)) =
      MulAction.fixedPoints (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        (W.toAffine⁄(AlgebraicClosure ℚ)).Point :=
  Point.range_baseChange_eq_fixedPoints W.toAffine

end MetaMathlibExt.PointGaloisInvariantsTest
