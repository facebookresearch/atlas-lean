/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.KInjectiveDescent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Exact functors and actual injective models

The image of an injective resolution under an exact functor is a genuine
resolution of the image object. A chosen injective resolution of that
object receives a map from this image complex with the augmentation
retained up to homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The actual image resolution maps to a chosen injective target model,
with the original augmentation preserved up to homotopy. -/
theorem exists_mapInjectiveResolution_homotopy {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    ∃ g : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
        J.cochainComplex,
      Nonempty (Homotopy
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ g)
        ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')) := by
  haveI : J.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective J.cochainComplex 0
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι') :=
    by infer_instance
  exact CochainComplex.IsKInjective.exists_desc_homotopy
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι')
    ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')

/-- A map of actual image resolutions which preserves the augmentation
up to homotopy is itself a quasi-isomorphism. -/
theorem quasiIso_mapInjectiveResolution_of_homotopy {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y))
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
      J.cochainComplex)
    (h : Homotopy
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ q)
      ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')) : QuasiIso q := by
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι') :=
    by infer_instance
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ q) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap, h.homologyMap_eq n]
    infer_instance
  exact quasiIso_of_comp_left
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι') q

/-- The actual image resolution admits a quasi-isomorphism to an
injective target model with the original augmentation retained. -/
theorem exists_mapInjectiveResolution {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    ∃ q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
        J.cochainComplex,
      QuasiIso q ∧ Nonempty (Homotopy
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ q)
        ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')) := by
  obtain ⟨q, ⟨h⟩⟩ := F.exists_mapInjectiveResolution_homotopy I J
  exact ⟨q, F.quasiIso_mapInjectiveResolution_of_homotopy I J q h, ⟨h⟩⟩

/-- A map from the actual image resolution to the supplied injective
target resolution, chosen from the native K-injective lifting property. -/
def mapInjectiveResolutionTo {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
      J.cochainComplex :=
  (F.exists_mapInjectiveResolution I J).choose

/-- The chosen image-resolution map is a genuine quasi-isomorphism. -/
theorem mapInjectiveResolution_quasiIso {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    QuasiIso (F.mapInjectiveResolutionTo I J) :=
  (F.exists_mapInjectiveResolution I J).choose_spec.1

/-- The chosen map retains the actual augmentation up to the homotopy
earned by the K-injective lifting property. -/
def mapInjectiveResolutionHomotopy {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    Homotopy
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫
        F.mapInjectiveResolutionTo I J)
      ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι') :=
  (F.exists_mapInjectiveResolution I J).choose_spec.2.some

/-- The augmentation homotopy gives the literal square after
localization, with the native single-complex comparison. -/
@[reassoc]
theorem mapInjectiveResolution_Q_fac [HasDerivedCategory.{wD} D] {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y))
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
      J.cochainComplex)
    (h : Homotopy
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ q)
      ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι') ≫
        DerivedCategory.Q.map q =
      DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Y) ≫
        DerivedCategory.Q.map J.ι' := by
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  exact DerivedCategory.Q_map_eq_of_homotopy D h

variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- The inverse image augmentation followed by the native single
comparison is the actual target-model map followed by its inverse
augmentation. All inverses here come from genuine resolution
quasi-isomorphisms. -/
@[reassoc]
theorem mapInjectiveResolution_inverse_augmentation {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y))
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
      J.cochainComplex)
    (h : Homotopy
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫ q)
      ((F.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')) :
    F.mapDerivedCategoryFactors.inv.app I.cochainComplex ≫
        F.mapDerivedCategory.map (CategoryTheory.inv (DerivedCategory.Q.map I.ι')) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app Y =
      DerivedCategory.Q.map q ≫ CategoryTheory.inv (DerivedCategory.Q.map J.ι') := by
  let a := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι'
  haveI : QuasiIso a := by dsimp [a]; infer_instance
  haveI : IsIso (DerivedCategory.Q.map a) := by infer_instance
  have htransport :
      F.mapDerivedCategoryFactors.inv.app I.cochainComplex ≫
          F.mapDerivedCategory.map (CategoryTheory.inv (DerivedCategory.Q.map I.ι')) =
        CategoryTheory.inv (DerivedCategory.Q.map a) ≫
          F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj Y) := by
    have hnat := F.mapDerivedCategoryFactors.inv.naturality I.ι'
    change DerivedCategory.Q.map a ≫
        F.mapDerivedCategoryFactors.inv.app I.cochainComplex =
      F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj Y) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map I.ι') at hnat
    apply (cancel_epi (DerivedCategory.Q.map a)).1
    change DerivedCategory.Q.map a ≫
        (F.mapDerivedCategoryFactors.inv.app I.cochainComplex ≫
          F.mapDerivedCategory.map (CategoryTheory.inv (DerivedCategory.Q.map I.ι'))) = _
    rw [← Category.assoc, hnat, Category.assoc, ← F.mapDerivedCategory.map_comp]
    simp only [IsIso.hom_inv_id, Functor.map_id, IsIso.hom_inv_id_assoc]
    exact Category.comp_id
      (F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj Y))
  rw [← Category.assoc, htransport, Category.assoc,
    F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
  apply (cancel_epi (DerivedCategory.Q.map a)).1
  apply (cancel_mono (DerivedCategory.Q.map J.ι')).1
  simpa only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id,
    Category.comp_id] using (F.mapInjectiveResolution_Q_fac I J q h).symm

/-- The actual image-resolution reader transports the inverse source
augmentation through the native single-object comparison and the
target augmentation. Every inverse comes from a genuine resolution. -/
@[reassoc]
theorem mapInjectiveResolution_augmentation_reader {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    F.mapDerivedCategoryFactors.hom.app I.cochainComplex ≫
        DerivedCategory.Q.map (F.mapInjectiveResolutionTo I J) =
      F.mapDerivedCategory.map (CategoryTheory.inv (DerivedCategory.Q.map I.ι')) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
        DerivedCategory.Q.map J.ι' := by
  apply (cancel_mono (CategoryTheory.inv (DerivedCategory.Q.map J.ι'))).1
  have h := F.mapInjectiveResolution_inverse_augmentation I J
    (F.mapInjectiveResolutionTo I J) (F.mapInjectiveResolutionHomotopy I J)
  have hreader := congrArg
    (fun k ↦ F.mapDerivedCategoryFactors.hom.app I.cochainComplex ≫ k) h
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, IsIso.hom_inv_id,
    Category.comp_id] using hreader.symm

/-- The homotopy-model reader is the actual inverse source
augmentation, native single-object comparison and target augmentation
after the quotient/localization identifications. -/
@[reassoc]
theorem mapInjectiveResolution_Qh_reader {Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (F.obj Y)) :
    F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex ≫
            (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
              (F.mapInjectiveResolutionTo I J)) =
      F.mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso C).hom.app I.cochainComplex ≫
            CategoryTheory.inv (DerivedCategory.Q.map I.ι')) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
        DerivedCategory.Q.map J.ι' ≫
        (DerivedCategory.quotientCompQhIso D).inv.app J.cochainComplex := by
  let eC := DerivedCategory.quotientCompQhIso C
  let eD := DerivedCategory.quotientCompQhIso D
  have hi : (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app I.cochainComplex =
      𝟙 _ := by
    simpa only [Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id] using
      (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv_hom_id_app I.cochainComplex
  have hiQ : DerivedCategory.Qh.map
      ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app I.cochainComplex) =
        𝟙 _ := by
    rw [hi]
    exact DerivedCategory.Qh.map_id _
  let q := (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
    (F.mapInjectiveResolutionTo I J)
  let qh := DerivedCategory.Qh.map q
  let a := F.mapDerivedCategory.map (eC.hom.app I.cochainComplex)
  let b := F.mapDerivedCategoryFactors.hom.app I.cochainComplex
  let c := eD.inv.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex)
  let qQ := DerivedCategory.Q.map (F.mapInjectiveResolutionTo I J)
  let r := eD.inv.app J.cochainComplex
  let s := F.mapDerivedCategory.map (CategoryTheory.inv (DerivedCategory.Q.map I.ι'))
  let t := (F.mapDerivedCategorySingleFunctor 0).hom.app Y
  let j := DerivedCategory.Q.map J.ι'
  let m := F.mapDerivedCategory.map
    (eC.hom.app I.cochainComplex ≫ CategoryTheory.inv (DerivedCategory.Q.map I.ι'))
  have hfactor₀ :
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) =
          a ≫ b ≫ c :=
    (F.mapDerivedCategoryFactorsh_hom_app I.cochainComplex).trans
      ((congrArg (fun k ↦ a ≫ b ≫ c ≫ k) hiQ).trans
        (congrArg (fun k ↦ a ≫ b ≫ k) (Category.comp_id c)))
  have hfactor :
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) ≫ qh =
          a ≫ b ≫ c ≫ qh :=
    (congrArg (fun k ↦ k ≫ qh) hfactor₀).trans
      ((Category.assoc a (b ≫ c) qh).trans
        (congrArg (fun k ↦ a ≫ k) (Category.assoc b c qh)))
  have hq : c ≫ qh = qQ ≫ r :=
    (eD.inv.naturality (F.mapInjectiveResolutionTo I J)).symm
  have hfactor' :
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) ≫ qh =
          a ≫ b ≫ qQ ≫ r :=
    hfactor.trans (congrArg (fun k ↦ a ≫ b ≫ k) hq)
  have haug : b ≫ qQ = s ≫ t ≫ j :=
    F.mapInjectiveResolution_augmentation_reader I J
  have hreader : a ≫ b ≫ qQ ≫ r = a ≫ s ≫ t ≫ j ≫ r :=
    (congrArg (fun k ↦ a ≫ k) (Category.assoc b qQ r).symm).trans
      ((congrArg (fun k ↦ a ≫ k ≫ r) haug).trans
        ((congrArg (fun k ↦ a ≫ k) (Category.assoc s (t ≫ j) r)).trans
          (congrArg (fun k ↦ a ≫ s ≫ k) (Category.assoc t j r))))
  have hmap : a ≫ s = m :=
    (F.mapDerivedCategory.map_comp (eC.hom.app I.cochainComplex)
      (CategoryTheory.inv (DerivedCategory.Q.map I.ι'))).symm
  have hmap' : a ≫ s ≫ t ≫ j ≫ r = m ≫ t ≫ j ≫ r :=
    (Category.assoc a s (t ≫ j ≫ r)).symm.trans
      (congrArg (fun k ↦ k ≫ t ≫ j ≫ r) hmap)
  have hquot :
      (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex ≫ q = q :=
    (congrArg (fun k ↦ k ≫ q)
      (Functor.mapHomotopyCategoryFactors_hom_app F I.cochainComplex)).trans
        (Category.id_comp q)
  have hleft :
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex ≫ q) =
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) ≫ qh :=
    congrArg (fun k ↦ F.mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.cochainComplex) ≫
        DerivedCategory.Qh.map k) hquot
  exact hleft.trans (hfactor'.trans (hreader.trans hmap'))

end CategoryTheory.Functor
