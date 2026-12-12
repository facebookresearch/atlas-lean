/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Components of the inverse coefficient-extension comparison

The inverse comparison between coefficient application and extension by zero
retains the coordinate isomorphism at every index in the embedding's image.
-/

@[expose] public noncomputable section

universe uI uJ uC vC uD vD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {ι : Type uI} {ι' : Type uJ} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The inverse extension comparison recovers the mapped coordinate isomorphism. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_inv_app_f_comp
    (e : c.Embedding c') (K : HomologicalComplex C c) (j : ι) (j' : ι') (hj : e.f j = j') :
    ((F.mapHomologicalComplexExtendIso e).inv.app K).f j' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom =
      F.map (K.extendXIso e hj).hom := by
  rw [← F.mapHomologicalComplexExtendIso_hom_app_f e K j j' hj, ← Category.assoc]
  have h : ((F.mapHomologicalComplexExtendIso e).inv.app K).f j' ≫
      ((F.mapHomologicalComplexExtendIso e).hom.app K).f j' = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom ((F.mapHomologicalComplexExtendIso e).inv_hom_id_app K) j'
  rw [h, Category.id_comp]

/-- The inverse component is the mapped coordinate isomorphism followed by the inverse
coordinate isomorphism in the coefficient-applied extension. -/
theorem mapHomologicalComplexExtendIso_inv_app_f
    (e : c.Embedding c') (K : HomologicalComplex C c) (j : ι) (j' : ι') (hj : e.f j = j') :
    ((F.mapHomologicalComplexExtendIso e).inv.app K).f j' =
      F.map (K.extendXIso e hj).hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hj).inv := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom).1
  rw [F.mapHomologicalComplexExtendIso_inv_app_f_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
