/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Coefficient transformations and extension by zero

The existing comparison between mapping coefficients and extending by zero
is natural in a transformation \(\alpha:F\to G\). In a degree in the image
of the embedding this is its original component naturality; outside the
image both maps have zero source. No preservation of cycles or homology
is needed for this complex-level square.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uI uJ uC vC uD vD

variable {I : Type uI} {J : Type uJ} {c : ComplexShape I} {d : ComplexShape J}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- **Coefficient square for mapping and zero extension.** The
comparison of \(F\) with extension by \(e\) commutes with the actual
coefficient transformation on both original complexes.

Source: derived here. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_hom_coefficient_naturality
    (α : F ⟶ G) (e : c.Embedding d) (K : HomologicalComplex C c) :
    (e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K) ≫
        (G.mapHomologicalComplexExtendIso e).hom.app K =
      (F.mapHomologicalComplexExtendIso e).hom.app K ≫
        (NatTrans.mapHomologicalComplex α d).app ((e.extendFunctor C).obj K) := by
  ext j
  cases hr : e.r j with
  | none =>
      exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X' e j hr).eq_of_src _ _
  | some i =>
      have hi : e.f i = j := e.f_eq_of_r_eq_some hr
      apply (cancel_mono (G.map (K.extendXIso e hi).hom)).mp
      change (HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex α c).app K) e).f j ≫
          ((G.mapHomologicalComplexExtendIso e).hom.app K).f j ≫
          G.map (K.extendXIso e hi).hom =
        ((F.mapHomologicalComplexExtendIso e).hom.app K).f j ≫
          α.app ((K.extend e).X j) ≫ G.map (K.extendXIso e hi).hom
      rw [G.mapHomologicalComplexExtendIso_hom_app_f e K i j hi,
        HomologicalComplex.extendMap_f _ e hi]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← α.naturality (K.extendXIso e hi).hom, ← Category.assoc,
        F.mapHomologicalComplexExtendIso_hom_app_f e K i j hi]

/-- **Inverse coefficient square for zero extension.** The inverse
comparison uses the same coefficient transformation and embedding charts.

Source: derived here. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_inv_coefficient_naturality
    (α : F ⟶ G) (e : c.Embedding d) (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexExtendIso e).inv.app K ≫
        (e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K) =
      (NatTrans.mapHomologicalComplex α d).app ((e.extendFunctor C).obj K) ≫
        (G.mapHomologicalComplexExtendIso e).inv.app K := by
  apply (cancel_mono (G.mapHomologicalComplexExtendIso e).hom.app K).mp
  simp only [Category.assoc, mapHomologicalComplexExtendIso_hom_coefficient_naturality,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor
