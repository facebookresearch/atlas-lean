/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentClosedEquivalence

/-!
# Canonical closed comparison coherence and replacement independence

The comparisons compose as their actual functors do. A natural transformation
between product preserving presentations intertwines their comparisons by
its original source and target components. For equivalences this yields
explicit comparison identities for the actual unit and counit. None of
these identities is supplied as a structure field.
-/

noncomputable section
universe uC vC uD vD uE vE
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  {E : Type uE} [Category.{vE} E] [CartesianMonoidalCategory E] [MonoidalClosed E]

/-- The identity functor retains the original internal Hom identity map. -/
theorem comparison_id (A B : C) : (comparison (𝟭 C) A).app B = 𝟙 ((ihom A).obj B) := by
  apply uncurry_injective
  rw [comparison_uncurry]
  simp [prodComparison_id, uncurry_eq]

/-- Sequential actual presentation comparisons give the comparison of their actual composite. -/
theorem comparison_comp (F : C ⥤ D) (G : D ⥤ E)
    [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) F]
    [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) G] (A B : C) :
    (comparison (F ⋙ G) A).app B =
      G.map ((comparison F A).app B) ≫ (comparison G (F.obj A)).app (F.obj B) := by
  apply uncurry_injective
  rw [comparison_uncurry, uncurry_natural_left, comparison_uncurry]
  simp only [Functor.comp_obj, Functor.comp_map]
  rw [← Category.assoc, ← prodComparison_inv_natural_whiskerLeft, Category.assoc,
    ← G.map_comp, comparison_evaluation, G.map_comp]
  simp only [prodComparison_comp, IsIso.inv_comp, ← Functor.map_inv, Category.assoc]

/-- A change of product preserving presentation retains all its actual Hom, source and target components. -/
theorem comparison_natTrans {F G : C ⥤ D}
    [Limits.PreservesFiniteProducts F] [Limits.PreservesFiniteProducts G]
    (α : F ⟶ G) (A B : C) :
    α.app ((ihom A).obj B) ≫ (comparison G A).app B ≫ (pre (α.app A)).app (G.obj B) =
      (comparison F A).app B ≫ (ihom (F.obj A)).map (α.app B) := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  have hprod := NatTrans.IsMonoidal.tensor (τ := α) (X := A) (Y := (ihom A).obj B)
  simp only [Functor.Monoidal.μ_of_cartesianMonoidalCategory] at hprod
  have hF : (prodComparisonIso F A ((ihom A).obj B)).inv =
      inv (prodComparison F A ((ihom A).obj B)) := by
    symm
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← prodComparisonIso_hom]
    exact Iso.hom_inv_id _
  have hG : (prodComparisonIso G A ((ihom A).obj B)).inv =
      inv (prodComparison G A ((ihom A).obj B)) := by
    symm
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← prodComparisonIso_hom]
    exact Iso.hom_inv_id _
  rw [hF, hG] at hprod
  have hev := α.naturality ((ihom.ev A).app B)
  change F.map ((ihom.ev A).app B) ≫ α.app B =
    α.app (A ⊗ (ihom A).obj B) ≫ G.map ((ihom.ev A).app B) at hev
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, comparison_uncurry,
    uncurry_natural_right, comparison_uncurry]
  rw [← tensorHom_def_assoc, ← Category.assoc, ← hprod, Category.assoc,
    ← hev, Category.assoc]

/-- Naturally isomorphic replacements preserve the same canonical comparison without a preservation premise. -/
theorem comparison_natIso {F G : C ⥤ D}
    [Limits.PreservesFiniteProducts F] [Limits.PreservesFiniteProducts G]
    (α : F ≅ G) (A B : C) :
    α.hom.app ((ihom A).obj B) ≫ (comparison G A).app B =
      (comparison F A).app B ≫ (ihom (F.obj A)).map (α.hom.app B) ≫
        (pre (α.inv.app A)).app (G.obj B) := by
  have h := congrArg (fun k => k ≫ (pre (α.inv.app A)).app (G.obj B))
    (comparison_natTrans α.hom A B)
  simpa only [Category.assoc, ← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id,
    pre_id, NatTrans.id_app, Functor.comp_obj, Category.comp_id] using h

/-- The original unit of an equivalence commutes with the two actual comparison maps. -/
@[reassoc] theorem comparison_equivalence_unit (e : C ≌ D) (A B : C) :
    e.unitIso.hom.app ((ihom A).obj B) ≫ e.inverse.map ((comparison e.functor A).app B) ≫
        (comparison e.inverse (e.functor.obj A)).app (e.functor.obj B) ≫
          (pre (e.unitIso.hom.app A)).app ((e.functor ⋙ e.inverse).obj B) =
      (ihom A).map (e.unitIso.hom.app B) := by
  have h := comparison_natTrans e.unitIso.hom A B
  rw [comparison_comp, comparison_id] at h
  change _ = 𝟙 ((ihom A).obj B) ≫ (ihom A).map (e.unitIso.hom.app B) at h
  simpa only [Category.id_comp, Category.assoc] using h

/-- The original counit of an equivalence commutes with both actual comparison maps. -/
@[reassoc] theorem comparison_equivalence_counit (e : C ≌ D) (A B : D) :
    e.functor.map ((comparison e.inverse A).app B) ≫
        (comparison e.functor (e.inverse.obj A)).app (e.inverse.obj B) ≫
          (ihom ((e.inverse ⋙ e.functor).obj A)).map (e.counitIso.hom.app B) =
      e.counitIso.hom.app ((ihom A).obj B) ≫ (pre (e.counitIso.hom.app A)).app B := by
  have h := comparison_natTrans e.counitIso.hom A B
  rw [comparison_comp, comparison_id] at h
  simpa only [Functor.id_obj, Category.id_comp, Category.comp_id, Category.assoc] using h.symm

end CategoryTheory.MonoidalClosedComparison
