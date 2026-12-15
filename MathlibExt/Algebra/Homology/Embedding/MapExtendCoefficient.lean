/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Tactic

/-!
# Coefficient naturality of extension by zero

A natural transformation of zero-preserving coefficient functors
commutes with the original map/extension comparison. In each retained
degree, the original extension-component isomorphisms reduce the square
to coefficient naturality. Outside the embedding, the original source
object is zero. The inverse comparison retains the same square.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uI uJ uC vC uD vD

variable {I : Type uI} {J : Type uJ} {c : ComplexShape I} {c' : ComplexShape J}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (α : F ⟶ G) (e : c.Embedding c')

/-- The actual coefficient map commutes with the original extension
comparison on every original complex. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_coefficient
    (K : HomologicalComplex C c) :
    (e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K) ≫
        (G.mapHomologicalComplexExtendIso e).hom.app K =
      (F.mapHomologicalComplexExtendIso e).hom.app K ≫
        (NatTrans.mapHomologicalComplex α c').app (K.extend e) := by
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    let x := K.extendXIso e hi
    let xF := ((F.mapHomologicalComplex c).obj K).extendXIso e hi
    let xG := ((G.mapHomologicalComplex c).obj K).extendXIso e hi
    have hF :
        ((F.mapHomologicalComplexExtendIso e).hom.app K).f j ≫ F.map x.hom = xF.hom :=
      F.mapHomologicalComplexExtendIso_hom_app_f e K i j hi
    have hG :
        ((G.mapHomologicalComplexExtendIso e).hom.app K).f j ≫ G.map x.hom = xG.hom :=
      G.mapHomologicalComplexExtendIso_hom_app_f e K i j hi
    have hα :
        ((e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K)).f j ≫
            xG.hom = xF.hom ≫ α.app (K.X i) := by
      change (HomologicalComplex.extendMap ((NatTrans.mapHomologicalComplex α c).app K) e).f j ≫
        xG.hom = xF.hom ≫ α.app (K.X i)
      rw [HomologicalComplex.extendMap_f _ e hi]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        NatTrans.mapHomologicalComplex_app_f]
    apply (cancel_mono (G.map x.hom)).1
    change
      (((e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K)).f j ≫
        ((G.mapHomologicalComplexExtendIso e).hom.app K).f j) ≫ G.map x.hom =
      (((F.mapHomologicalComplexExtendIso e).hom.app K).f j ≫
        α.app ((K.extend e).X j)) ≫ G.map x.hom
    calc
      (((e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K)).f j ≫
          ((G.mapHomologicalComplexExtendIso e).hom.app K).f j) ≫ G.map x.hom =
        ((e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K)).f j ≫ xG.hom := by
          rw [Category.assoc, hG]
      _ = xF.hom ≫ α.app (K.X i) := hα
      _ = (((F.mapHomologicalComplexExtendIso e).hom.app K).f j ≫ F.map x.hom) ≫
          α.app (K.X i) := by rw [hF]
      _ = (((F.mapHomologicalComplexExtendIso e).hom.app K).f j ≫
          α.app ((K.extend e).X j)) ≫ G.map x.hom := by
          rw [Category.assoc, α.naturality x.hom, ← Category.assoc]
  · have hz : IsZero ((((F.mapHomologicalComplex c).obj K).extend e).X j) :=
      HomologicalComplex.isZero_extend_X _ e j (not_exists.mp hj)
    exact hz.eq_of_src _ _

/-- The original map/extension comparison is natural in coefficient
transformations at the level of functors. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_coefficient_natTrans :
    Functor.whiskerRight (NatTrans.mapHomologicalComplex α c) (e.extendFunctor D) ≫
        (G.mapHomologicalComplexExtendIso e).hom =
      (F.mapHomologicalComplexExtendIso e).hom ≫
        Functor.whiskerLeft (e.extendFunctor C) (NatTrans.mapHomologicalComplex α c') := by
  apply NatTrans.ext
  funext K
  exact mapHomologicalComplexExtendIso_coefficient α e K

/-- The inverse comparison preserves the original coefficient
transformation through the same extension square. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_inv_coefficient
    (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexExtendIso e).inv.app K ≫
        (e.extendFunctor D).map ((NatTrans.mapHomologicalComplex α c).app K) =
      (NatTrans.mapHomologicalComplex α c').app (K.extend e) ≫
        (G.mapHomologicalComplexExtendIso e).inv.app K := by
  apply (cancel_mono ((G.mapHomologicalComplexExtendIso e).hom.app K)).1
  simp only [Category.assoc, mapHomologicalComplexExtendIso_coefficient,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor
