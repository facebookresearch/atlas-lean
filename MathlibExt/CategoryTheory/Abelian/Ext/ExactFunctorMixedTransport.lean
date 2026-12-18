/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedExtRoof
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionHomotopyNaturality

/-!
# Exact additive functor transport through actual supplied mixed models

The native additive cohomology functor map is precomposed and postcomposed
by actual chain maps into a supplied target projective model and target
injective model. Their original image-augmentation homotopies retain
the source pullback and coefficient transformation on native Ext.

Neither F(P) nor F(I) is assumed to be a resolved projective or injective
model. Only the original supplied models, the exact additive functor,
and the actual comparison maps/homotopies are required. Source and target
Ext universes stay independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.Functor

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {X Y : C} {U V : D}

/-- The actual additive mixed-class map through the given source and target chain comparisons. -/
def mapMixedClass (P : ProjectiveResolution X) (I : InjectiveResolution Y)
    (Q : ProjectiveResolution U) (J : InjectiveResolution V) (n : ℕ)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex) :
    CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →+
      CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ) :=
  (CohomologyClass.postcompMap ψ).comp
    ((CohomologyClass.precompMap φ).comp
      (CohomologyClass.mapAdditiveFunctor F P.cochainComplex I.cochainComplex (n : ℤ)))

/-- The given mixed cocycle has its actual functor image and original comparison components. -/
theorem mapMixedClass_mk (P : ProjectiveResolution X) (I : InjectiveResolution Y)
    (Q : ProjectiveResolution U) (J : InjectiveResolution V) (n : ℕ)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (z : Cocycle P.cochainComplex I.cochainComplex (n : ℤ)) :
    F.mapMixedClass P I Q J n φ ψ (CohomologyClass.mk z) =
      CohomologyClass.mk
        (((Cocycle.mapAdditiveFunctor F P.cochainComplex I.cochainComplex
          (n : ℤ) z).precomp φ).postcomp ψ) := by
  simp only [mapMixedClass, AddMonoidHom.comp_apply, CohomologyClass.mapAdditiveFunctor_mk,
    CohomologyClass.precompMap_mk, CohomologyClass.postcompMap_mk]

section Ext

variable [HasExt.{w} C] [HasExt.{w'} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Original comparison homotopies retain the native Ext map and its endpoint arrows. -/
theorem mapMixedClass_ext_read (P : ProjectiveResolution X) (I : InjectiveResolution Y)
    (Q : ProjectiveResolution U) (J : InjectiveResolution V) (n : ℕ)
    (f : U ⟶ F.obj X) (g : F.obj Y ⟶ V)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor D 0).map f))
    (hψ : Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor D 0).map g ≫ J.ι'))
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J n (F.mapMixedClass P I Q J n φ ψ z) =
      ((Ext.mk₀ f).comp
        ((ProjectiveResolution.mixedExtClass P I n z).mapExactFunctor F) (zero_add n)).comp
          (Ext.mk₀ g) (add_zero n) := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  have hp := DerivedCategory.Q_map_eq_of_homotopy hφ
  have hi := DerivedCategory.Q_map_eq_of_homotopy hψ
  simp only [Functor.map_comp] at hp hi
  have hl : inv (DerivedCategory.Q.map Q.π') ≫ DerivedCategory.Q.map φ =
      DerivedCategory.Q.map ((singleFunctor D 0).map f) ≫
        inv (DerivedCategory.Q.map (F.imageProjectiveAugmentation P)) := by
    rw [← cancel_mono (DerivedCategory.Q.map (F.imageProjectiveAugmentation P))]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [hp, IsIso.inv_hom_id_assoc]
  have hr : DerivedCategory.Q.map ψ ≫ inv (DerivedCategory.Q.map J.ι') =
      inv (DerivedCategory.Q.map (F.imageInjectiveAugmentation I)) ≫
        DerivedCategory.Q.map ((singleFunctor D 0).map g) := by
    rw [← cancel_epi (DerivedCategory.Q.map (F.imageInjectiveAugmentation I))]
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [hi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hrs := congrArg (fun a => a⟦(n : ℤ)⟧') hr
  simp only [Functor.map_comp] at hrs
  apply Ext.homEquiv.injective
  change (ProjectiveResolution.mixedExtClass Q J n
    (CohomologyClass.postcompMap ψ (CohomologyClass.precompMap φ
      (CohomologyClass.mapAdditiveFunctor F P.cochainComplex I.cochainComplex
        (n : ℤ) z)))).hom = _
  simp only [ProjectiveResolution.mixedExtClass_hom,
    CohomologyClass.toShiftedHom_postcompMap, CohomologyClass.toShiftedHom_precompMap,
    Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]
  rw [mapExactFunctor_mixedExtClass_hom F P I n z]
  calc
    _ = (inv (DerivedCategory.Q.map Q.π') ≫ DerivedCategory.Q.map φ) ≫
        (CohomologyClass.mapAdditiveFunctor F P.cochainComplex I.cochainComplex
          (n : ℤ) z).toShiftedHom ≫
        ((DerivedCategory.Q.map ψ)⟦(n : ℤ)⟧' ≫
          (inv (DerivedCategory.Q.map J.ι'))⟦(n : ℤ)⟧') := by
            simp only [Category.assoc]
    _ = _ := by rw [hl, hrs]; simp only [Category.assoc]

/-- Identity endpoint comparison homotopies retain exactly the existing intrinsic Ext transport. -/
theorem mapMixedClass_ext_read_identity (P : ProjectiveResolution X) (I : InjectiveResolution Y)
    (Q : ProjectiveResolution (F.obj X)) (J : InjectiveResolution (F.obj Y)) (n : ℕ)
    (φ : Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
    (ψ : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hφ : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π')
    (hψ : Homotopy (F.imageInjectiveAugmentation I ≫ ψ) J.ι')
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J n (F.mapMixedClass P I Q J n φ ψ z) =
      (ProjectiveResolution.mixedExtClass P I n z).mapExactFunctor F := by
  have hp : Homotopy (φ ≫ F.imageProjectiveAugmentation P)
      (Q.π' ≫ (singleFunctor D 0).map (𝟙 (F.obj X))) := by
    simpa only [Functor.map_id, Category.comp_id] using hφ
  have hi : Homotopy (F.imageInjectiveAugmentation I ≫ ψ)
      ((singleFunctor D 0).map (𝟙 (F.obj Y)) ≫ J.ι') := by
    simpa only [Functor.map_id, Category.id_comp] using hψ
  simpa only [Ext.mk₀_id_comp, Ext.comp_mk₀_id] using
    mapMixedClass_ext_read F P I Q J n (𝟙 _) (𝟙 _) φ ψ hp hi z

end Ext

end CategoryTheory.Functor
