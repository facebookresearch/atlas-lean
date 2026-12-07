/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeRepresentableReduction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Monomorphisms of shaped affine maps

The shape of a map between Yoneda presheaves is monic exactly when reduction of the
opposite algebra map is epic **in the category of reduced algebras**. The tests for
cancellation are maps into reduced algebras. No surjectivity condition on the algebra
map is required.
-/

public noncomputable section

open CategoryTheory Limits Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

private theorem mono_shape_reduced_iff {A B : Reduced.{0, 0} ℝ} (f : A ⟶ B) :
    Mono (infinitesimalShape.map (uliftYoneda.{w}.map f.hom.op)) ↔ Epi f := by
  let α := infinitesimalShape.map (uliftYoneda.{w}.map f.hom.op)
  change Mono α ↔ Epi f
  rw [NatTrans.mono_iff_mono_app]
  constructor
  · intro h
    constructor
    intro U g k hgk
    let : IsReduced U.obj := U.property
    let V := op (op U.obj)
    let q := (reductionUnit ℝ).app U.obj
    have hinj := (CategoryTheory.mono_iff_injective (α.app V)).mp (h V)
    have he : α.app V (ULift.up (g.hom ≫ q).op) = α.app V (ULift.up (k.hom ≫ q).op) := by
      have hc : f.hom ≫ g.hom = f.hom ≫ k.hom := congrArg (fun m ↦ m.hom) hgk
      change ULift.up (f.hom ≫ (g.hom ≫ q)).op = ULift.up (f.hom ≫ (k.hom ≫ q)).op
      rw [← Category.assoc, hc, Category.assoc]
    apply ObjectProperty.hom_ext
    apply (cancel_mono q).mp
    exact congrArg (fun a ↦ a.down.unop) (hinj he)
  · intro h X
    let U := (reductionReflector ℝ).obj X.unop.unop
    apply (CategoryTheory.mono_iff_injective _).mpr
    intro g k hgk
    let g' : B ⟶ U := ObjectProperty.homMk g.down.unop
    let k' : B ⟶ U := ObjectProperty.homMk k.down.unop
    have hc : f ≫ g' = f ≫ k' := by
      apply ObjectProperty.hom_ext
      exact congrArg (fun a ↦ a.down.unop) hgk
    have he := (cancel_epi f).mp hc
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    exact congrArg (fun m ↦ m.hom) he

/-- Monicity of the actual shaped map of representables detects epimorphy of the
reduced map, with cancellation taken in the full subcategory of reduced algebras. -/
theorem mono_shapeMap_uliftYoneda_iff {A B : CommAlgCat.{0} ℝ} (f : A ⟶ B) :
    Mono (infinitesimalShape.map (uliftYoneda.{w}.map f.op)) ↔
      Epi ((reductionReflector ℝ).map f) := by
  let e := shapeYonedaReductionNatIso.{w}
  let p := infinitesimalShape.map (uliftYoneda.{w}.map f.op)
  let q := infinitesimalShape.map (uliftYoneda.{w}.map ((reductionFunctor ℝ).map f).op)
  have h : q ≫ e.hom.app (op A) = e.hom.app (op B) ≫ p := e.hom.naturality f.op
  have hm : Mono p ↔ Mono q := by
    constructor
    · intro hp
      have : Mono (q ≫ e.hom.app (op A)) := h.symm ▸ inferInstanceAs (Mono (e.hom.app (op B) ≫ p))
      exact mono_of_mono q (e.hom.app (op A))
    · intro hq
      have : Mono (e.hom.app (op B) ≫ p) := h ▸ inferInstanceAs (Mono (q ≫ e.hom.app (op A)))
      exact (mono_comp_iff_of_isIso _ _).mp this
  exact hm.trans (mono_shape_reduced_iff ((reductionReflector ℝ).map f))

end SyntheticDifferentialGeometry.Affine
