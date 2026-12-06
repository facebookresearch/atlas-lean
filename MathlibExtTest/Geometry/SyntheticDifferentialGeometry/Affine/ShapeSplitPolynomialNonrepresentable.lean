/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeSplitPolynomialNonrepresentable

/-!
# Consumer tests for the split polynomial coordinate

The two variables have distinct values at a dual-number test algebra. On shape sections,
the retraction reads the selected coordinate, and the section along the chosen coordinate
preserves that coordinate and sets the other to zero.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev Line := of ℝ (Polynomial ℝ)
private abbrev Plane := of ℝ (MvPolynomial Bool ℝ)
private abbrev Dual := of ℝ (DualNumber ℝ)
private abbrev U : Locusᵒᵖ := op (op Dual)
private abbrev ShapedPlane := infinitesimalShape.obj (uliftYoneda.{0}.obj (op Plane))
private abbrev ShapedLine := infinitesimalShape.obj (uliftYoneda.{0}.obj (op Line))
private abbrev chosen := (polynomialCoordinateRetract false).op
private abbrev shaped : Retract ShapedLine ShapedPlane := shapeYonedaRetract chosen

private def geometricPoint : Plane ⟶ Dual :=
  ofHom (MvPolynomial.aeval (fun b : Bool ↦ if b then 7 else 2 + DualNumber.eps))

private def q := (reductionUnit ℝ).app Dual
private def specimen : ShapedPlane.obj U := ULift.up (geometricPoint ≫ q).op
private def observe : (reductionFunctor ℝ).obj Dual ⟶ of ℝ ℝ :=
  reductionLift (ofHom (TrivSqZeroExt.fstHom ℝ ℝ ℝ))

example : observe (specimen.down.unop (MvPolynomial.X false)) = 2 ∧
    observe (specimen.down.unop (MvPolynomial.X true)) = 7 := by
  constructor
  · change observe (q (MvPolynomial.aeval _ (MvPolynomial.X false))) = 2
    rw [MvPolynomial.aeval_X]
    exact add_zero (2 : ℝ)
  · change observe (q (MvPolynomial.aeval _ (MvPolynomial.X true))) = 7
    rw [MvPolynomial.aeval_X]
    rfl

example : observe (((shaped.r.app U) specimen).down.unop Polynomial.X) = 2 := by
  change observe (q (geometricPoint (Polynomial.aeval (MvPolynomial.X false) Polynomial.X))) = 2
  rw [Polynomial.aeval_X]
  change observe (q (MvPolynomial.aeval _ (MvPolynomial.X false))) = 2
  rw [MvPolynomial.aeval_X]
  exact add_zero (2 : ℝ)

private def projected : ShapedPlane.obj U := shaped.i.app U (shaped.r.app U specimen)

example : observe (projected.down.unop (MvPolynomial.X false)) = 2 ∧
    observe (projected.down.unop (MvPolynomial.X true)) = 0 := by
  constructor
  · change observe (q (geometricPoint (Polynomial.aeval (MvPolynomial.X false)
      (polynomialCoordinateProjection false (MvPolynomial.X false))))) = 2
    rw [polynomialCoordinateProjection_X, Polynomial.aeval_X]
    change observe (q (MvPolynomial.aeval _ (MvPolynomial.X false))) = 2
    rw [MvPolynomial.aeval_X]
    exact add_zero (2 : ℝ)
  · change observe.hom (q.hom (geometricPoint.hom (Polynomial.aeval (MvPolynomial.X false)
      (polynomialCoordinateProjection false (MvPolynomial.X true))))) = 0
    rw [polynomialCoordinateProjection_X_ne false (i := true) (by decide),
      map_zero, map_zero, map_zero, map_zero]

example : ¬ ShapedPlane.IsRepresentable := not_isRepresentable_shape_mvPolynomial Bool
