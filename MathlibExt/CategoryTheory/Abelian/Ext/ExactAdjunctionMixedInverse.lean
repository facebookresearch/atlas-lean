/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactAdjunctionMixedTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedComparison

/-!
# Native counit and inverse exact-adjunction transport in mixed models

For exact additive adjoints F⊣G, the actual F-image class with the original
counit coefficient arrow reads the existing inverse adjunction Ext
equivalence. Supplied source/target comparison maps and augmentation
homotopies retain their original models. The counit need not be an Iso.

The inverse mixed map is bijective and retains native degree-zero and
left/right Yoneda readers. No Ext equivalence, resolution or functor
factory is replaced, and no enough-object or image-preservation condition
is imposed.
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
  (P : ProjectiveResolution X) (I : InjectiveResolution (G.obj Y))
  (Q : ProjectiveResolution (F.obj X)) (J : InjectiveResolution Y)

/-- Actual counit comparison data reads the inverse native adjunction Ext equivalence. -/
theorem mapMixedClass_extEquiv_symm (n : ℕ)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π')
    (hψ : Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor D 0).map (adj.counit.app Y) ≫ J.ι'))
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J n (F.mapMixedClass P I Q J n φ ψ z) =
      adj.extEquiv.symm (ProjectiveResolution.mixedExtClass P I n z) := by
  have hp : Homotopy (φ ≫ F.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor D 0).map (𝟙 (F.obj X))) := by
    simpa only [Functor.map_id, Category.comp_id] using hφ
  rw [F.mapMixedClass_ext_read P I Q J n (𝟙 _) (adj.counit.app Y) φ ψ hp hψ,
    Ext.mk₀_id_comp, Adjunction.extEquiv_symm_apply]

/-- The actual counit mixed map is bijective without an Iso assumption on the counit. -/
theorem mapMixedClass_extEquiv_symm_bijective (n : ℕ)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π')
    (hψ : Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor D 0).map (adj.counit.app Y) ≫ J.ι')) :
    Function.Bijective (F.mapMixedClass P I Q J n φ ψ) := by
  constructor
  · intro z z' h
    apply ProjectiveResolution.mixedExtClass_injective P I n
    apply adj.extEquiv.symm.injective
    simpa only [mapMixedClass_extEquiv_symm adj P I Q J n φ ψ hφ hψ] using
      congrArg (ProjectiveResolution.mixedExtClass Q J n) h
  · intro z'
    obtain ⟨z, hz⟩ := ProjectiveResolution.mixedExtClass_surjective P I n
      (adj.extEquiv (ProjectiveResolution.mixedExtClass Q J n z'))
    refine ⟨z, ProjectiveResolution.mixedExtClass_injective Q J n ?_⟩
    rw [mapMixedClass_extEquiv_symm adj P I Q J n φ ψ hφ hψ, hz, Equiv.symm_apply_apply]

/-- An original degree-zero source map reads the native inverse adjunction Hom map. -/
theorem mapMixedClass_extEquiv_symm_mk₀
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π')
    (hψ : Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor D 0).map (adj.counit.app Y) ≫ J.ι')) (f : X ⟶ G.obj Y) :
    ProjectiveResolution.mixedExtClass Q J 0
      (F.mapMixedClass P I Q J 0 φ ψ (ProjectiveResolution.mixedMapClass P I f)) =
        Ext.mk₀ ((adj.homEquiv X Y).symm f) := by
  rw [mapMixedClass_extEquiv_symm adj P I Q J 0 φ ψ hφ hψ,
    ProjectiveResolution.mixedMapClass_ext_read, Adjunction.extEquiv_symm_mk₀]

section LeftProducts

variable {X₂ : C} (B : InjectiveResolution X₂) (T : ProjectiveResolution X₂)

/-- The actual inverse-adjoint mixed reader retains native left Yoneda products through F. -/
theorem mapMixedClass_extEquiv_symm_left_product (n m p : ℕ) (h : n + m = p)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π')
    (hψ : Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor D 0).map (adj.counit.app Y) ≫ J.ι'))
    (z : CohomologyClass P.cochainComplex B.cochainComplex (n : ℤ))
    (z' : CohomologyClass T.cochainComplex I.cochainComplex (m : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J p
      (F.mapMixedClass P I Q J p φ ψ
        (ProjectiveResolution.mixedCohomologyComp P B T I n m p h z z')) =
      ((ProjectiveResolution.mixedExtClass P B n z).mapExactFunctor F).comp
        (adj.extEquiv.symm (ProjectiveResolution.mixedExtClass T I m z')) h := by
  rw [mapMixedClass_extEquiv_symm adj P I Q J p φ ψ hφ hψ,
    ProjectiveResolution.mixedCohomologyComp_ext_read, Adjunction.extEquiv_symm_naturality_left]

end LeftProducts

section RightProducts

variable {Y' : D} (T : ProjectiveResolution Y) (K : InjectiveResolution Y')
  (U : ProjectiveResolution (G.obj Y)) (V : InjectiveResolution (G.obj Y'))
  (L : InjectiveResolution Y')

/-- The actual inverse-adjoint mixed reader retains native right products before G transport. -/
theorem mapMixedClass_extEquiv_symm_right_product
    (c : ExactFunctorMixedComparison G T K U V) (n m p : ℕ) (h : n + m = p)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj V.cochainComplex ⟶ L.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π')
    (hψ : Homotopy (F.imageInjectiveAugmentation V ≫ ψ)
      ((singleFunctor D 0).map (adj.counit.app Y') ≫ L.ι'))
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass T.cochainComplex K.cochainComplex (m : ℤ)) :
    ProjectiveResolution.mixedExtClass Q L p
      (F.mapMixedClass P V Q L p φ ψ
        (ProjectiveResolution.mixedCohomologyComp P I U V n m p h z (c.mapClass m z'))) =
      (adj.extEquiv.symm (ProjectiveResolution.mixedExtClass P I n z)).comp
        (ProjectiveResolution.mixedExtClass T K m z') h := by
  rw [mapMixedClass_extEquiv_symm adj P V Q L p φ ψ hφ hψ,
    ProjectiveResolution.mixedCohomologyComp_ext_read,
    ExactFunctorMixedComparison.mapClass_ext_read, Adjunction.extEquiv_symm_naturality_right]

end RightProducts

end CategoryTheory.Adjunction
