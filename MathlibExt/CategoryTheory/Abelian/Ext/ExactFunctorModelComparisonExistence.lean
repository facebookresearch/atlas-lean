/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedTransport
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyZeroHomotopy

/-!
# Actual supplied-model comparison maps for an exact additive functor

A supplied target projective model Q lifts any original source arrow
through the actual image augmentation F(P)→single(FX), on cohomology.
Its native degree-zero cocycle gives an actual comparison chain map
whose augmentation square commutes up to native homotopy.

Dually, a supplied target injective model J gives an actual comparison
F(I)→J for any original coefficient arrow. The actual K-projective and
K-injective augmentation bijections prove existence. No preservation of
projective/injective objects by F is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.Functor

universe u v u' v' w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} {U V : D}

/-- A supplied target projective model gives an actual image comparison and source homotopy. -/
theorem exists_image_projective_comparison (P : ProjectiveResolution X)
    (Q : ProjectiveResolution U) (f : U ⟶ F.obj X) :
    ∃ φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex,
      Nonempty (Homotopy (φ ≫ F.imageProjectiveAugmentation P)
        (Q.π' ≫ (singleFunctor D 0).map f)) := by
  obtain ⟨z, hz⟩ := (CohomologyClass.postcompMap_bijective_of_isKProjective
    (F := Q.cochainComplex) 0 (F.imageProjectiveAugmentation P)).surjective
      (CohomologyClass.mk (Cocycle.ofHom (Q.π' ≫ (singleFunctor D 0).map f)))
  obtain ⟨z, rfl⟩ := z.mk_surjective
  let φ := Cocycle.homOf z
  refine ⟨φ, (CohomologyClass.mk_ofHom_eq_iff _ _).1 ?_⟩
  have hφ : CohomologyClass.mk (Cocycle.ofHom φ) = CohomologyClass.mk z := by
    rw [Cocycle.ofHom_homOf_eq_self]
  have hc := CohomologyClass.postcompMap_mk_ofHom φ (F.imageProjectiveAugmentation P)
  rw [hφ] at hc
  exact hc.symm.trans hz

/-- A supplied target injective model gives an actual image comparison and coefficient homotopy. -/
theorem exists_image_injective_comparison (I : InjectiveResolution Y)
    (J : InjectiveResolution V) (g : F.obj Y ⟶ V) :
    ∃ ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex,
      Nonempty (Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
        ((singleFunctor D 0).map g ≫ J.ι')) := by
  obtain ⟨z, hz⟩ := (CohomologyClass.precompMap_bijective_of_isKInjective
    (G := J.cochainComplex) 0 (F.imageInjectiveAugmentation I)).surjective
      (CohomologyClass.mk (Cocycle.ofHom ((singleFunctor D 0).map g ≫ J.ι')))
  obtain ⟨z, rfl⟩ := z.mk_surjective
  let ψ := Cocycle.homOf z
  refine ⟨ψ, (CohomologyClass.mk_ofHom_eq_iff _ _).1 ?_⟩
  have hψ : CohomologyClass.mk (Cocycle.ofHom ψ) = CohomologyClass.mk z := by
    rw [Cocycle.ofHom_homOf_eq_self]
  have hc := CohomologyClass.precompMap_mk_ofHom (F.imageInjectiveAugmentation I) ψ
  rw [hψ] at hc
  exact hc.symm.trans hz

end CategoryTheory.Functor
