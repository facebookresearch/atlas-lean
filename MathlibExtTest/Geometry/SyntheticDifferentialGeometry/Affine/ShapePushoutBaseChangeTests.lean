/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MvPolynomial.Eval
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeMapIso
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapePushoutBaseChange

/-!
# A nilpotent quotient after two-variable base change

The nilradical quotient of the real dual numbers is pushed out along the coefficient inclusion
into a polynomial algebra in two variables. A point of the actual pushout over reduced reals
kills the original infinitesimal coefficient but retains distinct values on the two variables.
-/

noncomputable section

open CategoryTheory Limits Opposite CommAlgCat
open SyntheticDifferentialGeometry.Affine

namespace ShapePushoutBaseChangeTests

private abbrev Dual := DualNumber ℝ
private abbrev A := CommAlgCat.of ℝ Dual
private abbrev I := nilradical Dual
private abbrev B := CommAlgCat.of ℝ (Dual ⧸ I)
private abbrev Poly := CommAlgCat.of ℝ (MvPolynomial (Fin 2) Dual)
private abbrev Test := CommAlgCat.of ℝ ℝ
private abbrev Red := (reductionFunctor ℝ).obj Test

private abbrev f : A ⟶ B := ofHom (Ideal.Quotient.mkₐ ℝ I)
private abbrev g : A ⟶ Poly := ofHom (IsScalarTower.toAlgHom ℝ Dual (MvPolynomial (Fin 2) Dual))
private abbrev push := pushout f g
private abbrev right : Poly ⟶ push := pushout.inr f g

example : IsIso (infinitesimalShape.map (uliftYoneda.{0}.map right.op)) :=
  isIso_shapeMap_uliftYoneda_pushout_inr f g
    ((isIso_shapeMap_uliftYoneda_quotient_iff.{0} I).mpr le_rfl)

private abbrev aug : A ⟶ Test := ofHom (TrivSqZeroExt.fstHom ℝ ℝ ℝ)
private abbrev redUnit : Test ⟶ Red := (reductionUnit ℝ).app Test

private def pointValues (i : Fin 2) : ℝ := if i = 0 then 2 else 3

private def polynomialPoint : Poly ⟶ Red :=
  ofHom (MvPolynomial.aevalTower (aug ≫ redUnit).hom (fun i ↦ redUnit (pointValues i)))

private def quotientPoint : B ⟶ Red := reductionLift (aug ≫ redUnit)

private theorem compatible : f ≫ quotientPoint = g ≫ polynomialPoint := by
  have h : g ≫ polynomialPoint = aug ≫ redUnit := by
    apply CommAlgCat.hom_ext
    exact MvPolynomial.aevalTower_comp_toAlgHom _ _
  exact (reductionUnit_comp_lift (aug ≫ redUnit)).trans h.symm

private def pushoutPoint : push ⟶ Red := pushout.desc quotientPoint polynomialPoint compatible

private def shapedPoint : Poly ⟶ Red :=
  (((infinitesimalShape.map (uliftYoneda.{0}.map right.op)).app (op (op Test)))
    (ULift.up pushoutPoint.op)).down.unop

private theorem point_readback : shapedPoint = polynomialPoint :=
  show pushout.inr f g ≫ pushoutPoint = polynomialPoint from
    pushout.inr_desc quotientPoint polynomialPoint compatible

private abbrev readReal : Red ⟶ Test := reductionLift (𝟙 Test)

private theorem readReal_unit (a : ℝ) : readReal (redUnit a) = a :=
  ConcreteCategory.congr_hom (reductionUnit_comp_lift (𝟙 Test)) a

private theorem variable_readback (i : Fin 2) :
    readReal (shapedPoint (MvPolynomial.X i)) = pointValues i := by
  rw [point_readback]
  have h : polynomialPoint (MvPolynomial.X i) = redUnit (pointValues i) :=
    MvPolynomial.aevalTower_X _ _ i
  rw [h, readReal_unit]

example : readReal (shapedPoint (MvPolynomial.X 0)) = 2 ∧
    readReal (shapedPoint (MvPolynomial.X 1)) = 3 :=
  ⟨variable_readback 0, variable_readback 1⟩

-- The base-change leg kills a nonzero coefficient, independently of the points used above.
example : g DualNumber.eps ≠ 0 ∧ right (g DualNumber.eps) = 0 ∧
    shapedPoint (g DualNumber.eps) = 0 := by
  have hε : (DualNumber.eps : Dual) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg TrivSqZeroExt.snd h)
  have hf : f DualNumber.eps = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)
  have hpush := ConcreteCategory.congr_hom (pushout.condition (f := f) (g := g)) DualNumber.eps
  change pushout.inl f g (f DualNumber.eps) = right (g DualNumber.eps) at hpush
  rw [hf, map_zero] at hpush
  refine ⟨?_, hpush.symm, ?_⟩
  · change MvPolynomial.C (DualNumber.eps : Dual) ≠ 0
    intro h
    exact hε (MvPolynomial.C_injective (Fin 2) Dual (h.trans (map_zero MvPolynomial.C).symm))
  · change pushoutPoint (right (g DualNumber.eps)) = 0
    rw [← hpush, map_zero]

end ShapePushoutBaseChangeTests
