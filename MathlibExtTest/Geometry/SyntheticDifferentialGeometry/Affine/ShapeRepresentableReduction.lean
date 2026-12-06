/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeRepresentableReduction

/-!
# Consumer tests for reduction of represented affine loci under shape

Two generalized points at the dual-number stage remain distinct after passing through the
comparison in either direction. The represented affine line also gives a counterexample to
identifying a shaped representable with an unshaped reduced representable.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev Dual := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev Source := CommAlgCat.of ℝ (DualNumber ℝ × DualNumber ℝ)
private abbrev Stage : Locusᵒᵖ := op (op Dual)
private abbrev Red (A : CommAlgCat.{0} ℝ) := (reductionFunctor ℝ).obj A

private def leftPoint : Source ⟶ Red Dual :=
  CommAlgCat.ofHom (AlgHom.fst ℝ (DualNumber ℝ) (DualNumber ℝ)) ≫ (reductionUnit ℝ).app Dual

private def rightPoint : Source ⟶ Red Dual :=
  CommAlgCat.ofHom (AlgHom.snd ℝ (DualNumber ℝ) (DualNumber ℝ)) ≫ (reductionUnit ℝ).app Dual

private def marker : Source := (1, 0)

private def forward (f : Red Source ⟶ Red Dual) : Source ⟶ Red Dual :=
  ((shapeYonedaReductionIso.{0} Source).hom.app Stage (ULift.up f.op)).down.unop

private def backward (f : Source ⟶ Red Dual) : Red Source ⟶ Red Dual :=
  ((shapeYonedaReductionIso.{0} Source).inv.app Stage (ULift.up f.op)).down.unop

private theorem eps_ne_zero : (DualNumber.eps : DualNumber ℝ) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

example : ¬ IsReduced Dual ∧ ¬ IsReduced Source := by
  constructor
  · intro h
    let := h
    exact eps_ne_zero (IsReduced.eq_zero _ ⟨2, DualNumber.eps_pow_two⟩)
  · intro h
    let := h
    have hn : IsNilpotent ((DualNumber.eps, 0) : Source) := by
      refine ⟨2, Prod.ext DualNumber.eps_pow_two ?_⟩
      change (0 : DualNumber ℝ) ^ 2 = 0
      simp
    exact eps_ne_zero (congrArg Prod.fst (IsReduced.eq_zero _ hn))

private theorem forward_readback : forward (reductionLift leftPoint) marker = 1 ∧
    forward (reductionLift rightPoint) marker = 0 := by
  unfold forward
  simp only [shapeYonedaReductionIso_hom_app_apply, reductionUnit_comp_lift]
  exact ⟨map_one ((reductionUnit ℝ).app Dual).hom, map_zero ((reductionUnit ℝ).app Dual).hom⟩

private theorem backward_readback : backward leftPoint ((reductionUnit ℝ).app Source marker) = 1 ∧
    backward rightPoint ((reductionUnit ℝ).app Source marker) = 0 := by
  unfold backward
  simp only [shapeYonedaReductionIso_inv_app_apply, reductionUnit_app_apply]
  exact ⟨map_one ((reductionUnit ℝ).app Dual).hom, map_zero ((reductionUnit ℝ).app Dual).hom⟩

example : forward (reductionLift leftPoint) ≠ forward (reductionLift rightPoint) ∧
    backward leftPoint ≠ backward rightPoint := by
  have one_ne_zero' : (1 : Red Dual) ≠ 0 := by
    intro h
    let observer : Red Dual ⟶ CommAlgCat.of ℝ ℝ :=
      reductionLift (CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℝ ℝ ℝ))
    have h' := congrArg (fun a : Red Dual ↦ observer a) h
    exact one_ne_zero ((map_one observer.hom).symm.trans (h'.trans (map_zero observer.hom)))
  constructor
  · intro h
    have h' := congrArg (fun f : Source ⟶ Red Dual ↦ f marker) h
    rw [forward_readback.1, forward_readback.2] at h'
    exact one_ne_zero' h'
  · intro h
    have h' := congrArg (fun f : Red Source ⟶ Red Dual ↦ f ((reductionUnit ℝ).app Source marker)) h
    rw [backward_readback.1, backward_readback.2] at h'
    exact one_ne_zero' h'

example (f : Source ⟶ Red Dual) : forward (backward f) = f := by
  simp only [forward, backward, shapeYonedaReductionIso_hom_app_apply,
    shapeYonedaReductionIso_inv_app_apply, reductionUnit_comp_lift]

example (f : Red Source ⟶ Red Dual) : backward (forward f) = f := by
  exact congrArg (fun x ↦ x.down.unop)
    (congrArg (fun α ↦ α.app Stage (ULift.up f.op))
      (shapeYonedaReductionIso.{0} Source).hom_inv_id)

example (f : op Source ⟶ op Dual) :
    (locusReduction ⋙ uliftYoneda.{0} ⋙ infinitesimalShape).map f ≫
        (shapeYonedaReductionIso.{0} Dual).hom =
      (shapeYonedaReductionIso.{0} Source).hom ≫ (uliftYoneda.{0} ⋙ infinitesimalShape).map f :=
  shapeYonedaReductionNatIso.{0}.hom.naturality f

private abbrev LineAlgebra := CommAlgCat.of ℝ (Polynomial ℝ)
private abbrev Line : Presheaf.{0} := uliftYoneda.{0}.obj (op LineAlgebra)

private def linePoint (z : DualNumber ℝ) : Line.obj Stage :=
  ULift.up (CommAlgCat.ofHom (Polynomial.aeval z)).op

private theorem distinct_line_points : linePoint 0 ≠ linePoint DualNumber.eps := by
  intro h
  have hx := congrArg (fun f : Line.obj Stage ↦ f.down.unop Polynomial.X) h
  change Polynomial.aeval (0 : DualNumber ℝ) Polynomial.X =
    Polynomial.aeval (DualNumber.eps : DualNumber ℝ) Polynomial.X at hx
  rw [Polynomial.aeval_X, Polynomial.aeval_X] at hx
  exact eps_ne_zero hx.symm

private theorem equal_shaped_line_points :
    (shapeUnit.app Line).app Stage (linePoint 0) =
      (shapeUnit.app Line).app Stage (linePoint DualNumber.eps) := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply Polynomial.algHom_ext
  change (reductionUnit ℝ).app Dual (Polynomial.aeval (0 : DualNumber ℝ) Polynomial.X) =
    (reductionUnit ℝ).app Dual
      (Polynomial.aeval (DualNumber.eps : DualNumber ℝ) Polynomial.X)
  rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero, reductionUnit_app_apply]
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)).symm

private theorem not_isIso_line_unit : ¬ IsIso (shapeUnit.app Line) := by
  intro h
  let := h
  have hi : IsIso ((shapeUnit.app Line).app Stage) := inferInstance
  exact distinct_line_points (((isIso_iff_bijective _).mp hi).1 equal_shaped_line_points)

/-- Even for the reduced polynomial algebra, the shaped line cannot be the unshaped
representable of the nilradical quotient. -/
example :
    ¬ Nonempty (infinitesimalShape.obj Line ≅ uliftYoneda.{0}.obj (op (Red LineAlgebra))) := by
  rintro ⟨e⟩
  let e' : infinitesimalShape.obj Line ≅ Line :=
    e.trans (uliftYoneda.{0}.mapIso (asIso ((reductionUnit ℝ).app LineAlgebra)).op)
  apply not_isIso_line_unit
  have h := shapeUnit.naturality e'.inv
  change e'.inv ≫ shapeUnit.app (infinitesimalShape.obj Line) =
    shapeUnit.app Line ≫ infinitesimalShape.map e'.inv at h
  have he : shapeUnit.app Line =
      e'.inv ≫ shapeUnit.app (infinitesimalShape.obj Line) ≫ infinitesimalShape.map e'.hom := by
    rw [← Category.assoc, h, Category.assoc, ← infinitesimalShape.map_comp, e'.inv_hom_id,
      infinitesimalShape.map_id, Category.comp_id]
  rw [he]
  infer_instance
