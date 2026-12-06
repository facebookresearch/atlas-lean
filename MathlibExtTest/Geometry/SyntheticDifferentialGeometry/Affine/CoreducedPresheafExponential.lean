/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedPresheafExponential

/-!
# Consumer tests for the affine presheaf exponential comparison

A section of the reduced exponential specifies, at each later stage, the map given by
squaring its input and adding the transported parameter. A projection of affine coordinate
algebras changes the parameter before evaluation in the ambient exponential.
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open SyntheticDifferentialGeometry.Affine

private def sections : ReducedPresheaf.{1} where
  obj U := ULift.{1} U.unop.unop.obj
  map f := TypeCat.ofHom fun x ↦ ULift.up (f.unop.unop.hom x.down)

local instance (priority := 10000) (P : ReducedPresheaf.{1}) : Closed P :=
  FunctorToTypes.closed.{0, 0, 1} P

local instance (priority := 10000) (P : Presheaf.{1}) : Closed P :=
  FunctorToTypes.closed.{0, 0, 1} P

private abbrev K : ReducedPresheaf.{1} := (ihom sections).obj sections
private abbrev E := extendFromReduced.{1}
private abbrev X : Presheaf.{1} := E.obj sections
private abbrev r := CommAlgCat.reductionReflector ℝ
private abbrev A := CommAlgCat.of ℝ (ℝ × ℝ)
private abbrev B := CommAlgCat.of ℝ ℝ
private abbrev U : Locusᵒᵖ := op (op A)
private abbrev V : Locusᵒᵖ := op (op B)
private abbrev Ur : ReducedLocusᵒᵖ := op (op (r.obj A))
private abbrev Vr : ReducedLocusᵒᵖ := op (op (r.obj B))
private def projection : A ⟶ B := CommAlgCat.ofHom (AlgHom.fst ℝ ℝ ℝ)
private def arrow : U ⟶ V := projection.op.op

private def qA : A →ₐ[ℝ] (r.obj A).obj := Ideal.Quotient.mkₐ ℝ (nilradical A)
private def qB : B →ₐ[ℝ] (r.obj B).obj := Ideal.Quotient.mkₐ ℝ (nilradical B)
private def parameter : sections.obj Ur := ULift.up (qA (5, 7))

private def squarePlus {W : ReducedLocusᵒᵖ} (p : sections.obj W) : K.obj W := by
  change (sections.functorHom sections).obj W
  exact {
    app Z f := TypeCat.ofHom fun x ↦ ULift.up (x.down ^ 2 + (sections.map f p).down)
    naturality := by
      intro Z Z' g f
      ext x
      apply ULift.ext
      change (g.unop.unop.hom x.down) ^ 2 + (sections.map (f ≫ g) p).down =
        g.unop.unop.hom (x.down ^ 2 + (sections.map f p).down)
      rw [map_add, map_pow]
      rfl }

private def newElement : (E.obj K).obj V := (E.obj K).map arrow (squarePlus parameter)
private abbrev compareExp := extendReducedExponentialIso.{0} sections sections
private def argument (a : ℝ) : sections.obj Vr := ULift.up (qB a)
private def observe : (r.obj B).obj →ₐ[ℝ] ℝ := (CommAlgCat.reductionLift (𝟙 B)).hom

/-- The two values are evaluations of the reindexed section via the actual comparison. -/
private def readEvaluation (a : ℝ) : ℝ :=
  observe (((ihom.ev X).app X).app V (argument a, compareExp.hom.app V newElement)).down

private theorem readEvaluation_eq (a : ℝ) : readEvaluation a = a ^ 2 + 5 := by
  let pc := CartesianMonoidalCategory.prodComparisonIso E sections K
  have hs : pc.hom ≫ uncurry (A := X) (X := X) compareExp.hom =
      E.map ((ihom.ev sections).app sections) := by
    have he := extendReducedExponentialIso_uncurry.{0} sections sections
    exact (congrArg (pc.hom ≫ ·) he).trans
      (pc.hom_inv_id_assoc (E.map ((ihom.ev sections).app sections)))
  have h := congrArg (fun m : E.obj (sections ⊗ K) ⟶ X ↦
    (m.app V (argument a, newElement)).down) hs
  have h' : (((ihom.ev X).app X).app V (argument a, compareExp.hom.app V newElement)).down =
      (qB a) ^ 2 + qB 5 := h
  unfold readEvaluation
  rw [h', map_add, map_pow]
  rfl

example : readEvaluation 2 = 9 ∧ readEvaluation 3 = 14 := by
  rw [readEvaluation_eq, readEvaluation_eq]
  norm_num

example : ((ihom X).obj X).map arrow (compareExp.hom.app U (squarePlus parameter)) =
    compareExp.hom.app V newElement := by
  have h := compareExp.hom.naturality arrow
  exact (congrArg (fun m : (E.obj K).obj U ⟶ ((ihom X).obj X).obj V ↦
    m (squarePlus parameter)) h).symm

private abbrev Xcore := extendCoreduced.obj sections

example : IsIso (shapeUnit.app ((ihom X).obj X)) :=
  isIso_shapeUnit_exponential.{0} Xcore Xcore

example : (coreducedExponentialIso.{0} Xcore Xcore).hom =
    curry (coreducedExtendedEvaluation.{0} Xcore Xcore) :=
  coreducedExponentialIso_hom_eq_curry.{0} Xcore Xcore
