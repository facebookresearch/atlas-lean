/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Additive

/-!
# Coefficient transport through zero extension and stupid truncation

A functor preserving zero morphisms commutes with zero extension along an embedding
of complex shapes. The coefficient comparison is the mapped native extension
coordinate in the retained range and the unique isomorphism of zero objects outside
that range. Its complex-map and naturality laws use the same original components.

Restriction is preserved definitionally, so the comparison also transports stupid
truncation. No exactness or preservation of arbitrary limits or colimits is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c')

/-- The mapped zero-extension term has the original retained coordinate. -/
def mapExtendXIso (K : HomologicalComplex C c) (i' : ι') :
    F.obj ((K.extend e).X i') ≅ (((F.mapHomologicalComplex c).obj K).extend e).X i' := by
  classical
  cases hi : e.r i' with
  | none =>
      have hK := K.isZero_extend_X' e i' hi
      have hF : IsZero (F.obj ((K.extend e).X i')) := by
        rw [IsZero.iff_id_eq_zero, ← F.map_id]
        rw [hK.eq_of_src (𝟙 _) 0, F.map_zero]
      exact hF.iso (((F.mapHomologicalComplex c).obj K).isZero_extend_X' e i' hi)
  | some i =>
      have h : e.f i = i' := e.f_eq_of_r_eq_some hi
      exact F.mapIso (K.extendXIso e h) ≪≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).symm

/-- The comparison retains the native extension coordinate on every original index. -/
@[reassoc]
theorem mapExtendXIso_hom_comp_extendXIso (K : HomologicalComplex C c)
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapExtendXIso F e K i').hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom =
      F.map (K.extendXIso e hi).hom := by
  have hr : e.r i' = some i := e.r_eq_some hi
  simp only [mapExtendXIso, hr, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The component comparison commutes with the actual extended differential. -/
theorem mapExtendXIso_hom_d (K : HomologicalComplex C c) (i' j' : ι') :
    (mapExtendXIso F e K i').hom ≫
        (((F.mapHomologicalComplex c).obj K).extend e).d i' j' =
      F.map ((K.extend e).d i' j') ≫ (mapExtendXIso F e K j').hom := by
  classical
  cases hi : e.r i' with
  | none =>
      have hK := K.isZero_extend_X' e i' hi
      have hF : IsZero (F.obj ((K.extend e).X i')) := by
        rw [IsZero.iff_id_eq_zero, ← F.map_id]
        rw [hK.eq_of_src (𝟙 _) 0, F.map_zero]
      exact hF.eq_of_src _ _
  | some i =>
      cases hj : e.r j' with
      | none =>
          exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X' e j' hj).eq_of_tgt _ _
      | some j =>
          have hi' : e.f i = i' := e.f_eq_of_r_eq_some hi
          have hj' : e.f j = j' := e.f_eq_of_r_eq_some hj
          apply (cancel_mono
            (((F.mapHomologicalComplex c).obj K).extendXIso e hj').hom).1
          simp only [K.extend_d_eq e hi' hj',
            ((F.mapHomologicalComplex c).obj K).extend_d_eq e hi' hj',
            Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            mapExtendXIso_hom_comp_extendXIso,
            mapExtendXIso_hom_comp_extendXIso_assoc]
          simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]

/-- A zero-preserving coefficient functor commutes with native zero extension. -/
def mapExtendIso (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  exact HomologicalComplex.Hom.isoOfComponents (mapExtendXIso F e K)
    (fun i' j' _ ↦ by exact mapExtendXIso_hom_d F e K i' j')

/-- The complex comparison has the original native coordinate on each retained term. -/
@[reassoc]
theorem mapExtendIso_hom_f_comp_extendXIso (K : HomologicalComplex C c)
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapExtendIso F e K).hom.f i' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom =
      F.map (K.extendXIso e hi).hom :=
  mapExtendXIso_hom_comp_extendXIso F e K hi

/-- Original complex morphisms commute with the coefficient-and-extension comparison. -/
@[reassoc]
theorem mapExtendIso_hom_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫ (mapExtendIso F e L).hom =
      (mapExtendIso F e K).hom ≫ extendMap ((F.mapHomologicalComplex c).map φ) e := by
  classical
  apply HomologicalComplex.hom_ext
  intro i'
  change F.map ((extendMap φ e).f i') ≫ (mapExtendXIso F e L i').hom =
    (mapExtendXIso F e K i').hom ≫ (extendMap ((F.mapHomologicalComplex c).map φ) e).f i'
  cases hi : e.r i' with
  | none =>
      have hK := K.isZero_extend_X' e i' hi
      have hF : IsZero (F.obj ((K.extend e).X i')) := by
        rw [IsZero.iff_id_eq_zero, ← F.map_id]
        rw [hK.eq_of_src (𝟙 _) 0, F.map_zero]
      exact hF.eq_of_src _ _
  | some i =>
      have h : e.f i = i' := e.f_eq_of_r_eq_some hi
      apply (cancel_mono (((F.mapHomologicalComplex c).obj L).extendXIso e h).hom).1
      simp only [extendMap_f φ e h,
        extendMap_f ((F.mapHomologicalComplex c).map φ) e h,
        Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        mapExtendXIso_hom_comp_extendXIso,
        mapExtendXIso_hom_comp_extendXIso_assoc]
      simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]

/-- The original extension comparison is natural over the whole category of complexes. -/
def mapExtendNatIso :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (mapExtendIso F e) (fun φ ↦ mapExtendIso_hom_naturality F e φ)

/-- A natural transformation of zero-preserving coefficient functors commutes with
the native extension comparison without an invertibility assumption. -/
@[reassoc]
theorem mapExtendIso_hom_coefficient_naturality
    {G : C ⥤ D} [G.PreservesZeroMorphisms] (α : F ⟶ G) (K : HomologicalComplex C c) :
    (α.mapHomologicalComplex c').app (K.extend e) ≫ (mapExtendIso G e K).hom =
      (mapExtendIso F e K).hom ≫ extendMap ((α.mapHomologicalComplex c).app K) e := by
  classical
  apply HomologicalComplex.hom_ext
  intro i'
  change α.app ((K.extend e).X i') ≫ (mapExtendIso G e K).hom.f i' =
    (mapExtendIso F e K).hom.f i' ≫ (extendMap ((α.mapHomologicalComplex c).app K) e).f i'
  cases hi : e.r i' with
  | none =>
      have hK := K.isZero_extend_X' e i' hi
      have hF : IsZero (F.obj ((K.extend e).X i')) := by
        rw [IsZero.iff_id_eq_zero, ← F.map_id]
        rw [hK.eq_of_src (𝟙 _) 0, F.map_zero]
      exact hF.eq_of_src _ _
  | some i =>
      have h : e.f i = i' := e.f_eq_of_r_eq_some hi
      apply (cancel_mono (((G.mapHomologicalComplex c).obj K).extendXIso e h).hom).1
      simp only [extendMap_f ((α.mapHomologicalComplex c).app K) e h,
        Category.assoc, Iso.inv_hom_id, Category.comp_id,
        mapExtendIso_hom_f_comp_extendXIso,
        mapExtendIso_hom_f_comp_extendXIso_assoc]
      exact (α.naturality (K.extendXIso e h).hom).symm

section StupidTruncation

variable [e.IsRelIff]

/-- Coefficient transport through the original stupid truncation, using the same extension. -/
def mapStupidTruncIso (K : HomologicalComplex C c') :
    (F.mapHomologicalComplex c').obj (K.stupidTrunc e) ≅
      ((F.mapHomologicalComplex c').obj K).stupidTrunc e :=
  mapExtendIso F e (K.restriction e)

/-- The stupid-truncation comparison retains the original coordinate on every retained term. -/
@[reassoc]
theorem mapStupidTruncIso_hom_f_comp_stupidTruncXIso (K : HomologicalComplex C c')
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapStupidTruncIso F e K).hom.f i' ≫
        (((F.mapHomologicalComplex c').obj K).stupidTruncXIso e hi).hom =
      F.map (K.stupidTruncXIso e hi).hom := by
  subst i'
  simpa only [mapStupidTruncIso, stupidTruncXIso_rfl] using
    mapExtendIso_hom_f_comp_extendXIso F e (K.restriction e) (i := i) rfl

/-- The coefficient comparison commutes with the original stupid-truncation maps. -/
@[reassoc]
theorem mapStupidTruncIso_hom_naturality {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (stupidTruncMap φ e) ≫
        (mapStupidTruncIso F e L).hom =
      (mapStupidTruncIso F e K).hom ≫
        stupidTruncMap ((F.mapHomologicalComplex c').map φ) e := by
  simpa only [mapStupidTruncIso, stupidTruncMap] using
    mapExtendIso_hom_naturality F e (restrictionMap φ e)

/-- Coefficient transformations preserve the original stupid-truncation comparison. -/
@[reassoc]
theorem mapStupidTruncIso_hom_coefficient_naturality
    {G : C ⥤ D} [G.PreservesZeroMorphisms] (α : F ⟶ G) (K : HomologicalComplex C c') :
    (α.mapHomologicalComplex c').app (K.stupidTrunc e) ≫
        (mapStupidTruncIso G e K).hom =
      (mapStupidTruncIso F e K).hom ≫
        stupidTruncMap ((α.mapHomologicalComplex c').app K) e := by
  simpa only [mapStupidTruncIso, stupidTruncMap] using
    mapExtendIso_hom_coefficient_naturality F e α (K.restriction e)

end StupidTruncation

end HomologicalComplex
