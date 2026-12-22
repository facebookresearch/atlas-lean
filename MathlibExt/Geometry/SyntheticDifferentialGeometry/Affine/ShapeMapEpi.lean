/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Epimorphisms of shaped affine representables

A point of a shaped affine representable is an algebra map into the reduction of the test
algebra. Surjectivity on those points detects a retraction of the reduced algebra map:
lifting the quotient point splits the reduced map, and any such splitting lifts all points.
-/

@[expose] public section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

/-- The shape of an affine Yoneda map is epic precisely when the reduced algebra map
admits a retraction in the full subcategory of reduced real algebras. -/
theorem epi_shapeMap_uliftYoneda_iff {A B : CommAlgCat.{0} ℝ} (f : A ⟶ B) :
    Epi (infinitesimalShape.map (uliftYoneda.{w}.map f.op)) ↔
      IsSplitMono ((reductionReflector ℝ).map f) := by
  let α := infinitesimalShape.map (uliftYoneda.{w}.map f.op)
  let q := reductionUnit.{0, 0} ℝ
  have natural : f ≫ q.app B = q.app A ≫ (reductionFunctor ℝ).map f := q.naturality f
  change Epi α ↔ _
  rw [NatTrans.epi_iff_epi_app]
  constructor
  · intro h
    let U : Locusᵒᵖ := op (op A)
    obtain ⟨x, hx⟩ := (CategoryTheory.epi_iff_surjective (α.app U)).mp (h U)
      (ULift.up (q.app A).op)
    let g : B ⟶ (reductionFunctor ℝ).obj A := x.down.unop
    have hg : f ≫ g = q.app A := congrArg (fun z ↦ z.down.unop) hx
    let r : (reductionFunctor ℝ).obj B ⟶ (reductionFunctor ℝ).obj A := reductionLift g
    refine ⟨⟨⟨ObjectProperty.homMk r, ?_⟩⟩⟩
    apply ObjectProperty.hom_ext
    change (reductionFunctor ℝ).map f ≫ r = 𝟙 _
    apply (cancel_epi (q.app A)).mp
    rw [← Category.assoc, ← natural, Category.assoc, Category.comp_id]
    change f ≫ (q.app B ≫ reductionLift g) = q.app A
    rw [reductionUnit_comp_lift]
    exact hg
  · rintro ⟨⟨s⟩⟩ U
    apply (CategoryTheory.epi_iff_surjective (α.app U)).mpr
    intro y
    let r : (reductionFunctor ℝ).obj B ⟶ (reductionFunctor ℝ).obj A := s.retraction.hom
    let t : A ⟶ (reductionFunctor ℝ).obj U.unop.unop := y.down.unop
    have hr : (reductionFunctor ℝ).map f ≫ r = 𝟙 _ :=
      congrArg (fun k ↦ k.hom) s.id
    let g := q.app B ≫ r ≫ reductionLift t
    refine ⟨ULift.up g.op, ?_⟩
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    change f ≫ (q.app B ≫ r ≫ reductionLift t) = t
    rw [← Category.assoc f (q.app B), natural, Category.assoc, ← Category.assoc
      ((reductionFunctor ℝ).map f) r, hr, Category.id_comp, reductionUnit_comp_lift]

end SyntheticDifferentialGeometry.Affine
