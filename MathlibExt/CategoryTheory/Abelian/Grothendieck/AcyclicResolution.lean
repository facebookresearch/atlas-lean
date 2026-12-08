/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Applying a right-exact functor to an acyclic resolution

Let `U` be additive and right exact, and let `R` be a projective
resolution of `X`. If all positive left-derived functors of `U` vanish
on `X`, the mapped augmentation `U(R) → U(X)[0]` is a quasi-isomorphism.

In degree zero the augmentation is computed by the preserved cokernel.
In positive degrees its source homology is the corresponding left-derived
object. This criterion applies to the columns of the Grothendieck
Cartan–Eilenberg model after taking opposites.
-/

@[expose] public noncomputable section

universe uD uE vD vE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ProjectiveResolution

variable {D : Type uD} {E : Type uE}
  [Category.{vD} D] [Category.{vE} E] [Abelian D] [Abelian E]
  [HasProjectiveResolutions D]
  (U : D ⥤ E) [U.Additive] {X : D} (R : ProjectiveResolution X)

/-- The augmentation obtained by mapping the resolution and its singleton target. -/
def mappedResolutionAugmentation :
    (U.mapHomologicalComplex (.down ℕ)).obj R.complex ⟶
      (ChainComplex.single₀ E).obj (U.obj X) :=
  (U.mapHomologicalComplex (.down ℕ)).map R.π ≫
    (HomologicalComplex.singleMapHomologicalComplex U (.down ℕ) 0).hom.app X

@[simp]
lemma mappedResolutionAugmentation_f_zero :
    (mappedResolutionAugmentation U R).f 0 = U.map (R.π.f 0) := by
  simp only [mappedResolutionAugmentation, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
    Functor.map_id, Category.comp_id, Category.id_comp]

/-- The degree-zero homology map followed by the singleton coordinate
is the preserved augmentation on opcycles. -/
@[reassoc]
lemma mappedResolutionAugmentation_homology_zero :
    HomologicalComplex.homologyMap (mappedResolutionAugmentation U R) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (U.obj X)).hom =
      ((U.mapHomologicalComplex (.down ℕ)).obj R.complex).homologyι 0 ≫
        R.fromLeftDerivedZero' U := by
  let K := (U.mapHomologicalComplex (.down ℕ)).obj R.complex
  let S := (ChainComplex.single₀ E).obj (U.obj X)
  let e := HomologicalComplex.singleObjOpcyclesSelfIso (.down ℕ) 0 (U.obj X)
  let α := mappedResolutionAugmentation U R
  have hp : S.pOpcycles 0 = e.hom := by
    rw [HomologicalComplex.singleObjOpcyclesSelfIso_hom]
    simp only [ChainComplex.single₀ObjXSelf, Iso.refl_inv, Category.id_comp]
  have hdesc : HomologicalComplex.opcyclesMap α 0 ≫ e.inv =
      R.fromLeftDerivedZero' U := by
    apply (cancel_epi (K.pOpcycles 0)).1
    rw [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
    change α.f 0 ≫ S.pOpcycles 0 ≫ e.inv = U.map (R.π.f 0)
    rw [mappedResolutionAugmentation_f_zero, hp, Iso.hom_inv_id, Category.comp_id]
  rw [← HomologicalComplex.homologyι_singleObjOpcyclesSelfIso_inv,
    HomologicalComplex.homologyι_naturality_assoc]
  exact congrArg (fun f => K.homologyι 0 ≫ f) hdesc

variable [PreservesFiniteColimits U]

/-- The mapped augmentation induces an isomorphism on degree-zero homology. -/
lemma mappedResolutionAugmentation_quasiIsoAt_zero :
    HomologicalComplex.QuasiIsoAt (mappedResolutionAugmentation U R) 0 := by
  let K := (U.mapHomologicalComplex (.down ℕ)).obj R.complex
  let e := ChainComplex.isoHomologyι₀ K ≪≫ asIso (R.fromLeftDerivedZero' U) ≪≫
    (HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (U.obj X)).symm
  have h : HomologicalComplex.homologyMap (mappedResolutionAugmentation U R) 0 = e.hom := by
    apply (cancel_mono
      (HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (U.obj X)).hom).1
    rw [mappedResolutionAugmentation_homology_zero]
    change K.homologyι 0 ≫ R.fromLeftDerivedZero' U =
      ((K.homologyι 0 ≫ R.fromLeftDerivedZero' U) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (U.obj X)).inv) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (U.obj X)).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ _).2
  rw [h]
  infer_instance

/-- Acyclicity of the resolved object gives the positive-degree augmentation comparisons. -/
lemma mappedResolutionAugmentation_quasiIsoAt_succ
    (hU : ∀ n : ℕ, IsZero ((U.leftDerived (n + 1)).obj X)) (n : ℕ) :
    HomologicalComplex.QuasiIsoAt (mappedResolutionAugmentation U R) (n + 1) := by
  have hz : IsZero (((U.mapHomologicalComplex (.down ℕ)).obj R.complex).homology (n + 1)) :=
    (hU n).of_iso (R.isoLeftDerivedObj U (n + 1)).symm
  apply (HomologicalComplex.quasiIsoAt_iff_exactAt' _ _
    (ChainComplex.exactAt_succ_single_obj (U.obj X) n)).2
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz

/-- The mapped augmentation of an acyclic object's resolution is a quasi-isomorphism. -/
theorem mappedResolutionAugmentation_quasiIso
    (hU : ∀ n : ℕ, IsZero ((U.leftDerived (n + 1)).obj X)) :
    HomologicalComplex.QuasiIso (mappedResolutionAugmentation U R) := by
  apply (HomologicalComplex.quasiIso_iff _).2
  intro n
  cases n with
  | zero => exact mappedResolutionAugmentation_quasiIsoAt_zero U R
  | succ n => exact mappedResolutionAugmentation_quasiIsoAt_succ U R hU n

end CategoryTheory.ProjectiveResolution
