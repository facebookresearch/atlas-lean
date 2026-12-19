/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

/-!
# Nonrepresentability of the infinitesimal shape of the real affine line

An ambient representing algebra for this shape would have a map to `ℝ[X]` whose descent to
its reduction has a section. A lift of the polynomial generator then distinguishes evaluation
at zero from evaluation at the infinitesimal generator of the real dual numbers. These points
agree after reduction of the test algebra, but the shaped presheaf is insensitive to that
reduction.
-/

noncomputable section

public section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

private abbrev Line := CommAlgCat.of ℝ (Polynomial ℝ)
private abbrev Dual := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev ShapedLine : Presheaf.{w} :=
  infinitesimalShape.obj (uliftYoneda.{w}.obj (op Line))

/-- The infinitesimal shape of the represented real polynomial line is not represented by any
object of the ambient category opposite to all small commutative real algebras. -/
theorem not_isRepresentable_shape_affineLine :
    ¬ (infinitesimalShape.obj
      (uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (Polynomial ℝ))))).IsRepresentable := by
  rintro ⟨Y, ⟨rep⟩⟩
  let q := reductionUnit.{0, 0} ℝ
  let red := reductionFunctor.{0, 0} ℝ
  let coordinate : ShapedLine.{w}.obj (op (op Line)) := ULift.up (q.app Line).op
  let back : Y.unop ⟶ Line := (rep.homEquiv.symm coordinate).unop
  let sectionMap : Line ⟶ red.obj Y.unop := (rep.homEquiv (𝟙 Y)).down.unop
  have hback : rep.homEquiv back.op = coordinate := rep.homEquiv.apply_symm_apply _
  have hcoordinate : sectionMap ≫ red.map back = q.app Line :=
    congrArg (fun x : ShapedLine.{w}.obj (op (op Line)) ↦ x.down.unop)
      ((rep.homEquiv_eq back.op).symm.trans hback)
  have hdescend : red.map back ≫ reductionLift (𝟙 Line) = reductionLift back := by
    apply (cancel_epi (q.app Y.unop)).mp
    rw [← Category.assoc, ← q.naturality back, Functor.id_map, Category.assoc]
    exact (congrArg (back ≫ ·) (reductionUnit_comp_lift (𝟙 Line))).trans
      ((Category.comp_id back).trans (reductionUnit_comp_lift back).symm)
  have hsection : sectionMap ≫ reductionLift back = 𝟙 Line := by
    rw [← hdescend, ← Category.assoc, hcoordinate, reductionUnit_comp_lift]
  obtain ⟨marker, hmarker⟩ := Ideal.Quotient.mk_surjective (sectionMap Polynomial.X)
  have hread : reductionLift back (q.app Y.unop marker) = Polynomial.X := by
    change (Ideal.Quotient.mk (nilradical Y.unop) marker : red.obj Y.unop) =
      sectionMap Polynomial.X at hmarker
    change reductionLift back (Ideal.Quotient.mk (nilradical Y.unop) marker) = _
    rw [hmarker]
    exact congrArg (fun f : Line ⟶ Line ↦ f Polynomial.X) hsection
  let evaluate (z : DualNumber ℝ) : Line ⟶ Dual := CommAlgCat.ofHom (Polynomial.aeval z)
  let pointAt (z : DualNumber ℝ) : Y.unop ⟶ Dual :=
    q.app Y.unop ≫ reductionLift back ≫ evaluate z
  have hcoefficient (z : DualNumber ℝ) : TrivSqZeroExt.snd (pointAt z marker) = z.snd := by
    change (Polynomial.aeval z (reductionLift back (q.app Y.unop marker))).snd = z.snd
    rw [hread, Polynomial.aeval_X]
  have hcollapse : pointAt 0 ≫ q.app Dual = pointAt DualNumber.eps ≫ q.app Dual := by
    suffices h : evaluate 0 ≫ q.app Dual = evaluate DualNumber.eps ≫ q.app Dual by
      simp only [pointAt, Category.assoc, h]
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    change q.app Dual (Polynomial.aeval (0 : DualNumber ℝ) Polynomial.X) =
      q.app Dual (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) Polynomial.X)
    rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero]
    exact (IsReduced.eq_zero _ ((show IsNilpotent (DualNumber.eps : DualNumber ℝ) from
      ⟨2, DualNumber.eps_pow_two⟩).map (q.app Dual).hom)).symm
  let stage : Locusᵒᵖ := op (op Dual)
  have hunit : IsIso ((shapeUnit.app ShapedLine.{w}).app stage) := inferInstance
  have hinj := ((isIso_iff_bijective _).mp hunit).1
  have hpoints : pointAt 0 = pointAt DualNumber.eps := by
    apply Quiver.Hom.op_inj
    apply rep.homEquiv.injective
    apply hinj
    change ShapedLine.{w}.map (q.app Dual).op.op (rep.homEquiv (pointAt 0).op) =
      ShapedLine.{w}.map (q.app Dual).op.op (rep.homEquiv (pointAt DualNumber.eps).op)
    rw [← rep.homEquiv_comp, ← rep.homEquiv_comp, ← op_comp, ← op_comp, hcollapse]
  have h := congrArg (fun f : Y.unop ⟶ Dual ↦ TrivSqZeroExt.snd (f marker)) hpoints
  rw [hcoefficient, hcoefficient] at h
  exact zero_ne_one h

end SyntheticDifferentialGeometry.Affine
