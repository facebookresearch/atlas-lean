/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Additive

/-!
# Mapping a native zero extension of a homological complex

A functor preserving zero morphisms commutes with the native zero
extension along a complex-shape embedding. The supported-degree charts
are its images of the original extension charts. At an unsupported
degree both original objects are proved zero. The comparison is natural
for every original complex map; no exactness or homology assumption is
needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w w'

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroObject D] [HasZeroMorphisms D]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (e : c.Embedding c')

private theorem mapped_isZero {X : C} (hX : IsZero X) : IsZero (F.obj X) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h := congrArg F.map ((IsZero.iff_id_eq_zero _).mp hX)
  simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using h

private def mapExtendCellIso (K : HomologicalComplex C c) (i' : ι') :
    F.obj ((K.extend e).X i') ≅ (((F.mapHomologicalComplex c).obj K).extend e).X i' := by
  classical
  by_cases h : ∃ i, e.f i = i'
  · exact F.mapIso (K.extendXIso e h.choose_spec) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec).symm
  · exact (mapped_isZero F (K.isZero_extend_X e i' (by simpa only [not_exists] using h))).iso
      (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i'
        (by simpa only [not_exists] using h))

private theorem mapExtendCellIso_hom_chart (K : HomologicalComplex C c)
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapExtendCellIso F e K i').hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom =
      F.map (K.extendXIso e hi).hom := by
  classical
  have h : ∃ j, e.f j = i' := ⟨i, hi⟩
  rw [mapExtendCellIso, dif_pos h]
  have he : h.choose = i := e.injective_f (h.choose_spec.trans hi.symm)
  subst i
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem mapExtendCellIso_comm (K : HomologicalComplex C c) (i' j' : ι') :
    (mapExtendCellIso F e K i').hom ≫
        (((F.mapHomologicalComplex c).obj K).extend e).d i' j' =
      F.map ((K.extend e).d i' j') ≫ (mapExtendCellIso F e K j').hom := by
  classical
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    by_cases hj : ∃ j, e.f j = j'
    · obtain ⟨j, hj⟩ := hj
      apply (cancel_mono (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom).mp
      calc
        _ = F.map (K.extendXIso e hi).hom ≫ F.map (K.d i j) := by
          rw [Category.assoc, ((F.mapHomologicalComplex c).obj K).extend_d_eq e hi hj]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [← Category.assoc, mapExtendCellIso_hom_chart]
          rfl
        _ = F.map ((K.extend e).d i' j' ≫ (K.extendXIso e hj).hom) := by
          rw [K.extend_d_eq e hi hj]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.map_comp]
        _ = F.map ((K.extend e).d i' j') ≫ F.map (K.extendXIso e hj).hom := F.map_comp _ _
        _ = _ := by rw [Category.assoc, mapExtendCellIso_hom_chart]
    · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e j'
        (by simpa only [not_exists] using hj)).eq_of_tgt _ _
  · exact (mapped_isZero F (K.isZero_extend_X e i'
      (by simpa only [not_exists] using hi))).eq_of_src _ _

/-- A zero-preserving functor commutes with the actual native extension
along any complex-shape embedding. The whole original differential is retained. -/
def mapComplexExtensionIso (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (mapExtendCellIso F e K)
    (fun i' j' _ => mapExtendCellIso_comm F e K i' j')

/-- The comparison retains the original supported-degree extension chart. -/
@[reassoc]
theorem mapComplexExtensionIso_hom_chart (K : HomologicalComplex C c)
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapComplexExtensionIso F e K).hom.f i' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom =
      F.map (K.extendXIso e hi).hom :=
  mapExtendCellIso_hom_chart F e K hi

/-- The comparison retains every original complex map under the native
extension functor, with no preservation-of-homology premise. -/
@[reassoc]
theorem mapComplexExtensionIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e) ≫
        (mapComplexExtensionIso F e L).hom =
      (mapComplexExtensionIso F e K).hom ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e := by
  classical
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    apply (cancel_mono (((F.mapHomologicalComplex c).obj L).extendXIso e hi).hom).mp
    change (F.map (HomologicalComplex.extendMap φ e).f i' ≫
        (mapComplexExtensionIso F e L).hom.f i') ≫ _ =
      ((mapComplexExtensionIso F e K).hom.f i' ≫
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e).f i') ≫ _
    calc
      _ = F.map (K.extendXIso e hi).hom ≫ F.map (φ.f i) := by
        rw [Category.assoc, mapComplexExtensionIso_hom_chart, ← CategoryTheory.Functor.map_comp,
          HomologicalComplex.extendMap_f φ e hi]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.map_comp]
      _ = _ := by
        rw [Category.assoc,
          HomologicalComplex.extendMap_f ((F.mapHomologicalComplex c).map φ) e hi]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← Category.assoc, mapComplexExtensionIso_hom_chart]
        rfl
  · exact (mapped_isZero F (K.isZero_extend_X e i'
      (by simpa only [not_exists] using hi))).eq_of_src _ _

/-- The native zero-extension comparison is a natural isomorphism of
the original prolongation and extension functors. -/
def mapComplexExtensionNatIso :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (mapComplexExtensionIso F e)
    (fun φ => mapComplexExtensionIso_naturality F e φ)

end CategoryTheory.Functor
