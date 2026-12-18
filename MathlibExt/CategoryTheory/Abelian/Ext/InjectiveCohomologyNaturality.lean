/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveSingleCocycle

/-!
# Native Ext naturality for provided injective resolutions

Actual source maps and compatible maps of supplied injective resolutions
intertwine the native cohomology equivalence with intrinsic Ext maps.
The inverse reader and original injective degree-arrow ExtMk constructor
retain the same maps and identity/model-choice coherence in every degree.

Only the provided injective models, Abelian C and explicit native HasExt
condition are used. No global enough-injectives hypothesis is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} {I : InjectiveResolution Y} {J : InjectiveResolution Y'} {n : ℕ}

/-- The native source map is the actual precomposition of the provided injective class. -/
theorem extEquivCohomologyClass_precomp (g : X' ⟶ X) (e : Ext.{w} X Y n) :
    CohomologyClass.precompMap ((singleFunctor C 0).map g) (I.extEquivCohomologyClass e) =
      I.extEquivCohomologyClass ((Ext.mk₀ g).comp e (zero_add n)) := by
  obtain ⟨f, hf, rfl⟩ := I.extMk_surjective e (n + 1) rfl
  rw [I.extEquivCohomologyClass_extMk, CohomologyClass.precompMap_mk,
    I.mk₀_comp_extMk f (n + 1) rfl hf g, I.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  rw [← Cocycle.fromSingleMk_precomp]
  congr 1
  simp only [Category.assoc]

/-- Every actual compatible injective lift gives the original intrinsic coefficient map. -/
theorem extEquivCohomologyClass_postcomp {g : Y ⟶ Y'} (φ : Hom I J g) (e : Ext.{w} X Y n) :
    CohomologyClass.postcompMap φ.hom' (I.extEquivCohomologyClass e) =
      J.extEquivCohomologyClass (e.comp (Ext.mk₀ g) (add_zero n)) := by
  obtain ⟨f, hf, rfl⟩ := I.extMk_surjective e (n + 1) rfl
  rw [I.extEquivCohomologyClass_extMk, CohomologyClass.postcompMap_mk,
    extMk_comp_mk₀ f (n + 1) rfl hf φ, J.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  rw [← Cocycle.fromSingleMk_postcomp]
  congr 1
  simp only [φ.hom'_f (n : ℤ) n rfl, Category.assoc, Iso.inv_hom_id_assoc]

/-- The original source map is natural through the existing native inverse injective reader. -/
theorem extEquivCohomologyClass_symm_precomp (I : InjectiveResolution Y) (g : X' ⟶ X)
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    I.extEquivCohomologyClass.symm (CohomologyClass.precompMap ((singleFunctor C 0).map g) x) =
      (Ext.mk₀ g).comp (I.extEquivCohomologyClass.symm x) (zero_add n) := by
  apply I.extEquivCohomologyClass.injective
  have h := extEquivCohomologyClass_precomp (I := I) (n := n) g
    (I.extEquivCohomologyClass.symm x)
  simpa only [Equiv.apply_symm_apply] using h

/-- The actual compatible coefficient lift is natural through the native inverse reader. -/
theorem extEquivCohomologyClass_symm_postcomp (I : InjectiveResolution Y) (J : InjectiveResolution Y')
    {g : Y ⟶ Y'} (φ : Hom I J g)
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm (CohomologyClass.postcompMap φ.hom' x) =
      (I.extEquivCohomologyClass.symm x).comp (Ext.mk₀ g) (add_zero n) := by
  apply J.extEquivCohomologyClass.injective
  have h := extEquivCohomologyClass_postcomp (n := n) φ (I.extEquivCohomologyClass.symm x)
  simpa only [Equiv.apply_symm_apply] using h

/-- Different compatible coefficient lifts of the same original arrow induce the same reader. -/
theorem cohomologyPostcomp_eq_of_same_lift {g : Y ⟶ Y'} (φ ψ : Hom I J g) :
    (CohomologyClass.postcompMap φ.hom' :
      CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) →+ _) =
        CohomologyClass.postcompMap ψ.hom' := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨e, rfl⟩ := I.extEquivCohomologyClass.surjective x
  rw [extEquivCohomologyClass_postcomp, extEquivCohomologyClass_postcomp]

/-- Every actual identity coefficient lift retains the same Ext class between the supplied models. -/
theorem extEquivCohomologyClass_symm_identity (I J : InjectiveResolution Y)
    (φ : Hom I J (𝟙 Y))
    (x : CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm (CohomologyClass.postcompMap φ.hom' x) =
      I.extEquivCohomologyClass.symm x := by
  simpa only [Ext.comp_mk₀_id] using extEquivCohomologyClass_symm_postcomp I J φ x

/-- Every compatible native identity lift acts bijectively on the actual injective cohomology classes. -/
theorem cohomologyPostcomp_identity_bijective (I J : InjectiveResolution Y) (φ : Hom I J (𝟙 Y)) :
    Function.Bijective (CohomologyClass.postcompMap φ.hom' :
      CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) →
      CohomologyClass ((singleFunctor C 0).obj X) J.cochainComplex (n : ℤ)) := by
  have h : (CohomologyClass.postcompMap φ.hom' :
      CohomologyClass ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ) → _) =
      fun x => J.extEquivCohomologyClass (I.extEquivCohomologyClass.symm x) := by
    funext x
    obtain ⟨e, rfl⟩ := I.extEquivCohomologyClass.surjective x
    simp only [extEquivCohomologyClass_postcomp, Ext.comp_mk₀_id, Equiv.symm_apply_apply]
  rw [h]
  exact J.extEquivCohomologyClass.bijective.comp I.extEquivCohomologyClass.symm.bijective

/-- Actual source maps retain the original injective single-cocycle ExtMk arrow. -/
theorem extMk_singleCocycle_precomp (I : InjectiveResolution Y) (g : X' ⟶ X)
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    I.extMk (singleCocycleArrow I n (z.precomp ((singleFunctor C 0).map g))) (n + 1) rfl
        (singleCocycleArrow_closed _ _ _) =
      (Ext.mk₀ g).comp (I.extMk (singleCocycleArrow I n z) (n + 1) rfl
        (singleCocycleArrow_closed _ _ _)) (zero_add n) := by
  simpa only [extMk_singleCocycle_eq, CohomologyClass.precompMap_mk] using
    extEquivCohomologyClass_symm_precomp I g (CohomologyClass.mk z)

/-- Actual compatible coefficient lifts retain the original injective single-cocycle ExtMk arrow. -/
theorem extMk_singleCocycle_postcomp (I : InjectiveResolution Y) (J : InjectiveResolution Y')
    {g : Y ⟶ Y'} (φ : Hom I J g)
    (z : Cocycle ((singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extMk (singleCocycleArrow J n (z.postcomp φ.hom')) (n + 1) rfl
        (singleCocycleArrow_closed _ _ _) =
      (I.extMk (singleCocycleArrow I n z) (n + 1) rfl
        (singleCocycleArrow_closed _ _ _)).comp (Ext.mk₀ g) (add_zero n) := by
  simpa only [extMk_singleCocycle_eq, CohomologyClass.postcompMap_mk] using
    extEquivCohomologyClass_symm_postcomp I J φ (CohomologyClass.mk z)

end CategoryTheory.InjectiveResolution
