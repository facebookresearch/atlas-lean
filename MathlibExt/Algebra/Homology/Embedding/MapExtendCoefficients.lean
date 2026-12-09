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

The mapped-extension comparison is natural in a transformation between the
coefficient functors. Only preservation of zero morphisms is needed. In
particular, a tensor coefficient functor need not preserve homology.

The native extension of a single complex is also natural in its coefficient
object. These two squares retain the actual extension maps and are used to
compare projective-resolution tensor homology in every degree.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ w w'

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasZeroObject D]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Extension of the coefficient transformation commutes with the actual
mapped-extension comparison, without a preservation-of-homology premise. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_hom_natTrans
    (α : F ⟶ G) (e : c.Embedding c') (K : HomologicalComplex C c) :
    HomologicalComplex.extendMap ((α.mapHomologicalComplex c).app K) e ≫
        (G.mapHomologicalComplexExtendIso e).hom.app K =
      (F.mapHomologicalComplexExtendIso e).hom.app K ≫
        (α.mapHomologicalComplex c').app (K.extend e) := by
  ext i'
  change (HomologicalComplex.extendMap ((α.mapHomologicalComplex c).app K) e).f i' ≫
      ((G.mapHomologicalComplexExtendIso e).hom.app K).f i' =
    ((F.mapHomologicalComplexExtendIso e).hom.app K).f i' ≫
      α.app ((K.extend e).X i')
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    have hleft :
        ((HomologicalComplex.extendMap ((α.mapHomologicalComplex c).app K) e).f i' ≫
          ((G.mapHomologicalComplexExtendIso e).hom.app K).f i') ≫
            G.map (K.extendXIso e hi).hom =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫ α.app (K.X i) := by
      rw [Category.assoc, G.mapHomologicalComplexExtendIso_hom_app_f e K i i' hi,
        HomologicalComplex.extendMap_f _ e hi]
      change ((((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
          α.app (K.X i) ≫ (((G.mapHomologicalComplex c).obj K).extendXIso e hi).inv) ≫
            (((G.mapHomologicalComplex c).obj K).extendXIso e hi).hom = _
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hright :
        (((F.mapHomologicalComplexExtendIso e).hom.app K).f i' ≫
          α.app ((K.extend e).X i')) ≫ G.map (K.extendXIso e hi).hom =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫ α.app (K.X i) := by
      rw [Category.assoc, ← α.naturality (K.extendXIso e hi).hom,
        ← Category.assoc, F.mapHomologicalComplexExtendIso_hom_app_f e K i i' hi]
    exact (cancel_mono (G.map (K.extendXIso e hi).hom)).mp (hleft.trans hright.symm)
  · have hzero : IsZero ((((F.mapHomologicalComplex c).obj K).extend e).X i') :=
      HomologicalComplex.isZero_extend_X _ e i' (by simpa only [not_exists] using hi')
    exact hzero.eq_of_src _ _

/-- The inverse mapped-extension square retains the same coefficient transformation. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_inv_natTrans
    (α : F ⟶ G) (e : c.Embedding c') (K : HomologicalComplex C c) :
    (α.mapHomologicalComplex c').app (K.extend e) ≫
        (G.mapHomologicalComplexExtendIso e).inv.app K =
      (F.mapHomologicalComplexExtendIso e).inv.app K ≫
        HomologicalComplex.extendMap ((α.mapHomologicalComplex c).app K) e := by
  apply (cancel_mono ((G.mapHomologicalComplexExtendIso e).hom.app K)).mp
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Category.comp_id] using congrArg
      (fun t => (F.mapHomologicalComplexExtendIso e).inv.app K ≫ t)
      (mapHomologicalComplexExtendIso_hom_natTrans α e K).symm

/-- A coefficient natural isomorphism commutes with mapped extension as an
equality of the actual isomorphism routes. -/
theorem mapHomologicalComplexExtendIso_natIso
    (α : F ≅ G) (e : c.Embedding c') (K : HomologicalComplex C c) :
    (e.extendFunctor D).mapIso ((α.mapHomologicalComplex c).app K) ≪≫
        (G.mapHomologicalComplexExtendIso e).app K =
      (F.mapHomologicalComplexExtendIso e).app K ≪≫
        (α.mapHomologicalComplex c').app (K.extend e) := by
  apply Iso.ext
  exact mapHomologicalComplexExtendIso_hom_natTrans α.hom e K

end CategoryTheory.Functor

namespace HomologicalComplex

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableEq ι] [DecidableEq ι']

/-- The native extension of a single complex preserves its actual coefficient map. -/
@[reassoc]
theorem extendSingleIso_hom_naturality (e : c.Embedding c') (i : ι) (i' : ι')
    (hi : e.f i = i') {X Y : C} (f : X ⟶ Y) :
    extendMap ((single C c i).map f) e ≫ (extendSingleIso e Y i i' hi).hom =
      (extendSingleIso e X i i' hi).hom ≫ (single C c' i').map f := by
  apply to_single_hom_ext
  simp only [comp_f, extendMap_f _ e hi, extendSingleIso_hom_f,
    single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- Extension by zero carries the single-complex functor to the single-complex
functor at the image degree, naturally in its coefficient. -/
def extendSingleFunctorIso (e : c.Embedding c') (i : ι) (i' : ι') (hi : e.f i = i') :
    single C c i ⋙ e.extendFunctor C ≅ single C c' i' :=
  NatIso.ofComponents (fun X => extendSingleIso e X i i' hi)
    (fun {_ _} f => extendSingleIso_hom_naturality e i i' hi f)

/-- The natural single-extension comparison has the original native component. -/
@[simp]
theorem extendSingleFunctorIso_hom_app (e : c.Embedding c')
    (i : ι) (i' : ι') (hi : e.f i = i') (X : C) :
    (extendSingleFunctorIso e i i' hi).hom.app X = (extendSingleIso e X i i' hi).hom := rfl

/-- Inverse naturality also retains the actual coefficient map of a single complex. -/
@[reassoc]
theorem extendSingleIso_inv_naturality (e : c.Embedding c') (i : ι) (i' : ι')
    (hi : e.f i = i') {X Y : C} (f : X ⟶ Y) :
    (single C c' i').map f ≫ (extendSingleIso e Y i i' hi).inv =
      (extendSingleIso e X i i' hi).inv ≫ extendMap ((single C c i).map f) e :=
  (extendSingleFunctorIso e i i' hi).inv.naturality f

end HomologicalComplex
