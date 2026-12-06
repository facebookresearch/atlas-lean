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

example :
    (CartesianMonoidalCategory.prodComparisonIso E sections K).hom ≫
      uncurry (A := X) (X := X) compareExp.hom = E.map ((ihom.ev sections).app sections) := by
  let pc := CartesianMonoidalCategory.prodComparisonIso E sections K
  have he := extendReducedExponentialIso_uncurry.{0} sections sections
  exact (congrArg (pc.hom ≫ ·) he).trans
    (pc.hom_inv_id_assoc (E.map ((ihom.ev sections).app sections)))

/-- Scalar observation of the reindexed section using only the reduced exponential. -/
private def readReducedEvaluation (a : ℝ) : ℝ :=
  observe (((ihom.ev sections).app sections).app Vr (argument a, newElement)).down

private theorem readReducedEvaluation_eq (a : ℝ) : readReducedEvaluation a = a ^ 2 + 5 := by
  change observe ((qB a) ^ 2 + qB 5) = a ^ 2 + 5
  rw [map_add, map_pow]
  rfl

example : readReducedEvaluation 2 = 9 ∧ readReducedEvaluation 3 = 14 := by
  rw [readReducedEvaluation_eq, readReducedEvaluation_eq]
  norm_num

private abbrev productNatIso := CartesianMonoidalCategory.prodComparisonNatIso E sections

private theorem productComparisonInverse (W : Locusᵒᵖ)
    (x : (X ⊗ E.obj K).obj W) : (productNatIso.inv.app K).app W x = x := by
  have hf : productNatIso.hom.app K = 𝟙 (X ⊗ E.obj K) := by
    change CartesianMonoidalCategory.prodComparison E sections K = 𝟙 _
    apply CartesianMonoidalCategory.hom_ext
    · exact (CartesianMonoidalCategory.prodComparison_fst E sections K).trans
        (Category.id_comp _).symm
    · exact (CartesianMonoidalCategory.prodComparison_snd E sections K).trans
        (Category.id_comp _).symm
  let forward : (X ⊗ E.obj K) ⟶ (X ⊗ E.obj K) := productNatIso.hom.app K
  let backward : (X ⊗ E.obj K) ⟶ (X ⊗ E.obj K) := productNatIso.inv.app K
  have hf' : forward = 𝟙 _ := hf
  have hi : forward ≫ backward = 𝟙 _ := productNatIso.hom_inv_id_app K
  rw [hf', Category.id_comp] at hi
  exact congrArg (fun m : (X ⊗ E.obj K) ⟶ (X ⊗ E.obj K) ↦ m.app W x) hi

private theorem readAmbientEvaluation_eq (a : ℝ) : readEvaluation a = a ^ 2 + 5 := by
  -- The native comparison is a mate: the ambient unit pairs the argument with the
  -- reindexed section, and the reduced counit evaluates after the product identification.
  unfold readEvaluation
  change observe ((E.map ((ihom.ev sections).app sections)).app V
    ((productNatIso.inv.app K).app V (argument a, newElement))).down = a ^ 2 + 5
  have hi := productComparisonInverse V (argument a, newElement)
  have hval : observe ((qB a) ^ 2 + qB 5) = a ^ 2 + 5 := by
    rw [map_add, map_pow]
    rfl
  exact (congrArg (fun t : (E.obj (sections ⊗ K)).obj V ↦
    observe (((E.map ((ihom.ev sections).app sections)).app V) t).down) hi).trans hval

example : readEvaluation 2 = 9 ∧ readEvaluation 3 = 14 := by
  rw [readAmbientEvaluation_eq, readAmbientEvaluation_eq]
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
