/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

open CategoryTheory Limits Opposite SyntheticDifferentialGeometry.Affine

universe w

private abbrev dualAlgebra := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev dualStage : Locusᵒᵖ := op (op dualAlgebra)

private def identityPoint : dualNumberDisk.{w}.obj dualStage := ULift.up (𝟙 _)

example : ((shapeUnit.app dualNumberDisk.{w}).app dualStage identityPoint).down.unop =
    (CommAlgCat.reductionUnit ℝ).app dualAlgebra := by
  change (𝟙 dualAlgebra) ≫ (CommAlgCat.reductionUnit ℝ).app dualAlgebra = _
  exact Category.id_comp _

example : (identityPoint.{w}.down.unop : dualAlgebra ⟶ dualAlgebra) DualNumber.eps ≠ 0 := by
  change (DualNumber.eps : DualNumber ℝ) ≠ 0
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

example :
    ((shapeUnit.app dualNumberDisk.{w}).app dualStage identityPoint).down.unop DualNumber.eps =
      0 := by
  change Ideal.Quotient.mk (nilradical dualAlgebra) DualNumber.eps = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

example (x : point.{w}.obj dualStage) :
    (diskContraction.inv.app dualStage x).down.unop.hom =
      (Algebra.ofId ℝ ((CommAlgCat.reductionFunctor ℝ).obj dualAlgebra)).comp
        (TrivSqZeroExt.fstHom ℝ ℝ ℝ) := by
  let : IsReduced (locusReduction.op.obj dualStage).unop.unop :=
    CommAlgCat.isReduced_reduction dualAlgebra
  exact DualNumber.algHom_eq_comp_fstHom _

example (x : (infinitesimalShape.obj dualNumberDisk.{w}).obj dualStage) :
    diskContraction.inv.app dualStage (diskContraction.hom.app dualStage x) = x := by
  exact congrArg (fun f : infinitesimalShape.obj dualNumberDisk.{w} ⟶ _ ↦ f.app dualStage x)
    diskContraction.hom_inv_id

example (x : point.{w}.obj dualStage) :
    diskContraction.hom.app dualStage (diskContraction.inv.app dualStage x) = x := by
  exact congrArg (fun f : point.{w} ⟶ point.{w} ↦ f.app dualStage x) diskContraction.inv_hom_id

example (X : Presheaf.{w}) (Y : CoreducedPresheaf.{w}) (f : X ⟶ Y.obj) :
    shapeUnit.app X ≫ ((shapeAdjunction.homEquiv X Y).symm f).hom = f := by
  have h := (shapeAdjunction.homEquiv X Y).apply_symm_apply f
  rw [Adjunction.homEquiv_unit] at h
  exact h

example (X : Presheaf.{w}) (Y : CoreducedPresheaf.{w}) (f : shapeReflector.obj X ⟶ Y) :
    (shapeAdjunction.homEquiv X Y).symm (shapeUnit.app X ≫ f.hom) = f := by
  have h := (shapeAdjunction.homEquiv X Y).symm_apply_apply f
  rw [Adjunction.homEquiv_unit] at h
  exact h

noncomputable example : shapeMonad.{w}.Algebra ≌ CoreducedPresheaf.{w} :=
  shapeMonad.algebraEquivalenceFixedPoints

example {X Y Z : Presheaf.{w}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : (infinitesimalShape.obj (pullback f g)).obj dualStage) :
    let a := (shapePullbackIso f g).hom.app dualStage x
    (pullback.fst (infinitesimalShape.map f) (infinitesimalShape.map g)).app dualStage a =
        (infinitesimalShape.map (pullback.fst f g)).app dualStage x ∧
      (pullback.snd (infinitesimalShape.map f) (infinitesimalShape.map g)).app dualStage a =
        (infinitesimalShape.map (pullback.snd f g)).app dualStage x := by
  exact ⟨congrArg (fun α ↦ α.app dualStage x)
      (PreservesPullback.iso_hom_fst infinitesimalShape f g),
    congrArg (fun α ↦ α.app dualStage x)
      (PreservesPullback.iso_hom_snd infinitesimalShape f g)⟩
