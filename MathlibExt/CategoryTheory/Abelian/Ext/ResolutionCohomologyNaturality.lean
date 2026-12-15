/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMaps
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Actual projective-resolution cohomology maps and intrinsic Ext

The native Ext equivalence for an arbitrary projective resolution
intertwines actual precomposition by a compatible resolution map and
postcomposition by a coefficient map. The comparison uses the native
Ext cocycle constructor and its actual lifted-complex components.

Any two compatible lifts induce the same cohomology-class map. Identity
and composition do not depend on a resolution or a lift choice. A native
projective-dimension bound also annihilates the Hom-complex cohomology
of every supplied projective resolution. Ext and category universes
remain independent; no resolution or functor factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' X'' Y Y' : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution X'}
  {T : ProjectiveResolution X''} {n : ℕ}

/-- The actual cochain precomposition by a compatible lift is the intrinsic Ext pullback. -/
theorem extEquivCohomologyClass_precomp {f : X ⟶ X'} (φ : Hom P Q f)
    (e : Ext.{w} X' Y n) :
    CohomologyClass.precompMap φ.hom' (Q.extEquivCohomologyClass e) =
      P.extEquivCohomologyClass ((Ext.mk₀ f).comp e (zero_add n)) := by
  obtain ⟨k, hk, rfl⟩ := Q.extMk_surjective e (n + 1) rfl
  rw [Q.extEquivCohomologyClass_extMk, CohomologyClass.precompMap_mk,
    ProjectiveResolution.mk₀_comp_extMk k (n + 1) rfl hk φ,
    P.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  rw [← Cocycle.toSingleMk_precomp]
  congr 1
  simp only [φ.hom'_f (-(n : ℤ)) n rfl, Category.assoc, Iso.inv_hom_id_assoc]

/-- Actual postcomposition of the native cohomology class is the intrinsic coefficient action. -/
theorem extEquivCohomologyClass_postcomp (g : Y ⟶ Y') (e : Ext.{w} X Y n) :
    CohomologyClass.postcompMap ((CochainComplex.singleFunctor C 0).map g)
        (P.extEquivCohomologyClass e) =
      P.extEquivCohomologyClass (e.comp (Ext.mk₀ g) (add_zero n)) := by
  obtain ⟨k, hk, rfl⟩ := P.extMk_surjective e (n + 1) rfl
  rw [P.extEquivCohomologyClass_extMk, CohomologyClass.postcompMap_mk,
    P.extMk_comp_mk₀ k (n + 1) rfl hk g, P.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  rw [← Cocycle.toSingleMk_postcomp]
  congr 1
  simp only [Category.assoc]

/-- Compatible resolution lifts of the same original map give the same actual cohomology map. -/
theorem cohomologyPrecomp_eq_of_same_lift {f : X ⟶ X'} (φ ψ : Hom P Q f) :
    (CohomologyClass.precompMap φ.hom' :
      CohomologyClass Q.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n →+ _) =
        CohomologyClass.precompMap ψ.hom' := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
  rw [extEquivCohomologyClass_precomp φ, extEquivCohomologyClass_precomp ψ]

/-- Every compatible lift of the identity acts as the identity on native cohomology classes. -/
theorem cohomologyPrecomp_identity (φ : Hom P P (𝟙 X)) :
    (CohomologyClass.precompMap φ.hom' :
      CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n →+ _) =
        AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨e, rfl⟩ := P.extEquivCohomologyClass.surjective x
  rw [extEquivCohomologyClass_precomp φ, Ext.mk₀_id_comp]
  rfl

/-- Every actual compatible identity comparison is bijective on native cohomology classes. -/
theorem cohomologyPrecomp_identity_bijective (Q : ProjectiveResolution X) (φ : Hom P Q (𝟙 X)) :
    Function.Bijective (CohomologyClass.precompMap φ.hom' :
      CohomologyClass Q.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n →
        CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n) := by
  have he :
      (CohomologyClass.precompMap φ.hom' :
        CohomologyClass Q.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n →
          CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n) =
      P.extEquivCohomologyClass ∘ Q.extEquivCohomologyClass.symm := by
    funext x
    obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
    rw [extEquivCohomologyClass_precomp φ, Ext.mk₀_id_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [he]
  exact P.extEquivCohomologyClass.bijective.comp Q.extEquivCohomologyClass.symm.bijective

/-- Actual successive resolution maps compose independently of the chosen composite lift. -/
theorem cohomologyPrecomp_composition {f : X ⟶ X'} {g : X' ⟶ X''}
    (φ : Hom P Q f) (ψ : Hom Q T g) (θ : Hom P T (f ≫ g)) :
    (CohomologyClass.precompMap φ.hom').comp (CohomologyClass.precompMap ψ.hom') =
      (CohomologyClass.precompMap θ.hom' :
        CohomologyClass T.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n →+ _) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨e, rfl⟩ := T.extEquivCohomologyClass.surjective x
  simp only [AddMonoidHom.comp_apply, extEquivCohomologyClass_precomp φ,
    extEquivCohomologyClass_precomp ψ, extEquivCohomologyClass_precomp θ,
    Ext.mk₀_comp_mk₀_assoc]

/-- Projective-dimension bounds annihilate the actual Hom-complex classes of every resolution. -/
theorem cohomologyClass_eq_zero_of_projectiveDimension (P : ProjectiveResolution X)
    (k : ℕ) [HasProjectiveDimensionLT X k] (hk : k ≤ n)
    (x : CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n) :
    x = 0 := by
  obtain ⟨e, rfl⟩ := P.extEquivCohomologyClass.surjective x
  rw [Ext.eq_zero_of_hasProjectiveDimensionLT e k hk]
  exact P.extEquivCohomologyClass_zero X n

end CategoryTheory.ProjectiveResolution
