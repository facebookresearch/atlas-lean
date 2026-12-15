/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionDegreeZero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Native exact-adjunction transport in supplied mixed models

For exact additive adjoint functors F⊣G, the existing native adjunction
Ext equivalence is the G-image mixed-class map with the original unit
source arrow. Actual supplied-model comparison homotopies give its
reader and prove bijectivity; the unit is not assumed to be an Iso.

Native left and right Yoneda naturality of the existing adjunction
equivalence retain mixed cohomology products. No enough-object or
resolved-object preservation condition or new Ext equivalence is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.Adjunction

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : F ⊣ G) {X : C} {Y : D}
  (P : ProjectiveResolution (F.obj X)) (I : InjectiveResolution Y)
  (Q : ProjectiveResolution X) (J : InjectiveResolution (G.obj Y))

/-- Actual unit-source comparison maps read the existing native exact-adjunction Ext equivalence. -/
theorem mapMixedClass_extEquiv (n : ℕ)
    (φ : Q.cochainComplex ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ G.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor C 0).map (adj.unit.app X)))
    (hψ : Homotopy (G.imageInjectiveAugmentation I ≫ ψ) J.ι')
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J n (G.mapMixedClass P I Q J n φ ψ z) =
      adj.extEquiv (ProjectiveResolution.mixedExtClass P I n z) := by
  have hi : Homotopy (G.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor C 0).map (𝟙 (G.obj Y)) ≫ J.ι') := by
    simpa only [Functor.map_id, Category.id_comp] using hψ
  rw [G.mapMixedClass_ext_read P I Q J n (adj.unit.app X) (𝟙 _) φ ψ hφ hi,
    Ext.comp_mk₀_id, Adjunction.extEquiv_apply]

/-- The actual adjoint mixed-class map is bijective through the native Ext equivalence. -/
theorem mapMixedClass_extEquiv_bijective (n : ℕ)
    (φ : Q.cochainComplex ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ G.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor C 0).map (adj.unit.app X)))
    (hψ : Homotopy (G.imageInjectiveAugmentation I ≫ ψ) J.ι') :
    Function.Bijective (G.mapMixedClass P I Q J n φ ψ) := by
  constructor
  · intro z z' h
    apply ProjectiveResolution.mixedExtClass_injective P I n
    apply adj.extEquiv.injective
    simpa only [mapMixedClass_extEquiv adj P I Q J n φ ψ hφ hψ] using
      congrArg (ProjectiveResolution.mixedExtClass Q J n) h
  · intro z'
    obtain ⟨z, hz⟩ := ProjectiveResolution.mixedExtClass_surjective P I n
      (adj.extEquiv.symm (ProjectiveResolution.mixedExtClass Q J n z'))
    refine ⟨z, ProjectiveResolution.mixedExtClass_injective Q J n ?_⟩
    rw [mapMixedClass_extEquiv adj P I Q J n φ ψ hφ hψ, hz, Equiv.apply_symm_apply]

/-- An actual original zero-degree map cocycle retains the native adjunction Hom reader. -/
theorem mapMixedClass_extEquiv_mk₀
    (φ : Q.cochainComplex ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ G.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor C 0).map (adj.unit.app X)))
    (hψ : Homotopy (G.imageInjectiveAugmentation I ≫ ψ) J.ι') (f : F.obj X ⟶ Y) :
    ProjectiveResolution.mixedExtClass Q J 0
      (G.mapMixedClass P I Q J 0 φ ψ (ProjectiveResolution.mixedMapClass P I f)) =
        Ext.mk₀ (adj.homEquiv X Y f) := by
  rw [mapMixedClass_extEquiv adj P I Q J 0 φ ψ hφ hψ,
    ProjectiveResolution.mixedMapClass_ext_read, Adjunction.extEquiv_mk₀]

section LeftProducts

variable {X₂ : C} (A : ProjectiveResolution X) (B : InjectiveResolution X₂)
  (L : InjectiveResolution (F.obj X₂)) (T : ProjectiveResolution (F.obj X₂))

/-- The actual adjoint mixed reader retains native left Yoneda products through F. -/
theorem mapMixedClass_extEquiv_left_product
    (c : ExactFunctorMixedComparison F A B P L) (n m p : ℕ) (h : n + m = p)
    (φ : Q.cochainComplex ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ G.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor C 0).map (adj.unit.app X)))
    (hψ : Homotopy (G.imageInjectiveAugmentation I ≫ ψ) J.ι')
    (z : CohomologyClass A.cochainComplex B.cochainComplex (n : ℤ))
    (z' : CohomologyClass T.cochainComplex I.cochainComplex (m : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J p
      (G.mapMixedClass P I Q J p φ ψ
        (ProjectiveResolution.mixedCohomologyComp P L T I n m p h (c.mapClass n z) z')) =
      (ProjectiveResolution.mixedExtClass A B n z).comp
        (adj.extEquiv (ProjectiveResolution.mixedExtClass T I m z')) h := by
  rw [mapMixedClass_extEquiv adj P I Q J p φ ψ hφ hψ,
    ProjectiveResolution.mixedCohomologyComp_ext_read,
    ExactFunctorMixedComparison.mapClass_ext_read, Adjunction.extEquiv_naturality_left]

end LeftProducts

section RightProducts

variable {Y' : D} (T : ProjectiveResolution Y) (K : InjectiveResolution Y')
  (L : InjectiveResolution (G.obj Y'))

/-- The actual adjoint mixed reader retains native right Yoneda products through G. -/
theorem mapMixedClass_extEquiv_right_product (n m p : ℕ) (h : n + m = p)
    (φ : Q.cochainComplex ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (G.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex ⟶ L.cochainComplex)
    (hφ : Homotopy (φ ≫ G.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor C 0).map (adj.unit.app X)))
    (hψ : Homotopy (G.imageInjectiveAugmentation K ≫ ψ) L.ι')
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass T.cochainComplex K.cochainComplex (m : ℤ)) :
    ProjectiveResolution.mixedExtClass Q L p
      (G.mapMixedClass P K Q L p φ ψ
        (ProjectiveResolution.mixedCohomologyComp P I T K n m p h z z')) =
      (adj.extEquiv (ProjectiveResolution.mixedExtClass P I n z)).comp
        ((ProjectiveResolution.mixedExtClass T K m z').mapExactFunctor G) h := by
  rw [mapMixedClass_extEquiv adj P K Q L p φ ψ hφ hψ,
    ProjectiveResolution.mixedCohomologyComp_ext_read, Adjunction.extEquiv_naturality_right]

end RightProducts

end CategoryTheory.Adjunction
