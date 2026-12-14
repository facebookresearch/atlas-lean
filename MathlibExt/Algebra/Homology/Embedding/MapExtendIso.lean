/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Embedding.IsSupported

/-!
# Mapping extension by zero

A zero-preserving functor commutes with extension of homological complexes
along an embedding of shapes. The comparison is obtained from the native
restriction and extension lifting maps. At a supported index it is the
original functor image of the native coordinate comparison.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Category Limits HomologicalComplex

variable {C D ι ι' : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
  {c : ComplexShape ι} {c' : ComplexShape ι'}
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (K : HomologicalComplex C c) (e : c.Embedding c') [e.IsRelIff]

/-- Restricting the mapped extension recovers the mapped original complex. -/
noncomputable def mapExtendRestrictionIso :
    ((F.mapHomologicalComplex c').obj (K.extend e)).restriction e ≅
      (F.mapHomologicalComplex c).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ F.mapIso (K.extendXIso e (i := i) rfl)) (fun i j _ ↦ by
      change F.map ((K.extendXIso e (i := i) rfl).hom) ≫ F.map (K.d i j) =
        F.map ((K.extend e).d (e.f i) (e.f j)) ≫
          F.map ((K.extendXIso e (i := j) rfl).hom)
      symm
      rw [K.extend_d_eq e rfl rfl]
      simp only [Functor.map_comp, Category.assoc]
      rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id])

/-- The native extension-lifting condition follows from zero support
outside the image of the embedding. -/
lemma mapExtendRestriction_hasLift :
    e.HasLift (F.mapExtendRestrictionIso K e).hom := by
  intro j hj i' hi'
  exact (HomologicalComplex.isZero_X_of_isStrictlySupported
    ((F.mapHomologicalComplex c').obj (K.extend e)) e i' (hj.notMem hi')).eq_of_src _ _

/-- The canonical comparison between mapping an extended complex and
extending its mapped complex. -/
noncomputable def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  let φ := e.liftExtend (F.mapExtendRestrictionIso K e).hom
    (F.mapExtendRestriction_hasLift K e)
  haveI : ∀ i', IsIso (φ.f i') := by
    intro i'
    by_cases h : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := h
      change IsIso ((e.liftExtend (F.mapExtendRestrictionIso K e).hom
        (F.mapExtendRestriction_hasLift K e)).f (e.f i))
      rw [e.isIso_liftExtend_f_iff _ _ (i := i) rfl]
      infer_instance
    · have h' : ∀ i, e.f i ≠ i' := fun i hi ↦ h ⟨i, hi⟩
      exact isIso_of_source_target_iso_zero (φ.f i')
        (HomologicalComplex.isZero_X_of_isStrictlySupported
          ((F.mapHomologicalComplex c').obj (K.extend e)) e i' h').isoZero
        (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i' h').isoZero
  letI : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact asIso φ

/-- At a supported index, the extension comparison has the actual
original coordinate formula. -/
@[reassoc]
lemma mapExtendIso_hom_f (i : ι) :
    (F.mapExtendIso K e).hom.f (e.f i) =
      F.map ((K.extendXIso e (i := i) rfl).hom) ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e (i := i) rfl).inv := by
  dsimp only [mapExtendIso]
  rw [e.liftExtend_f (F.mapExtendRestrictionIso K e).hom
    (F.mapExtendRestriction_hasLift K e) (i := i) rfl]
  simp [mapExtendRestrictionIso, HomologicalComplex.restrictionXIso]

end CategoryTheory.Functor
