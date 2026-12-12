/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
StacksFrontier/Homology/DerivedIndexing/Basic.lean
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean
https://github.com/AxiomMath/Stacks
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
License: Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The source file carries no author or copyright line.
Modifications: generic singleton comparison declarations use the present
namespace and typed native resolution components; unnecessary intermediate
step aliases are composed directly. The singleton-unit transports are authored
using native Mathlib APIs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomotopy
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Injective resolutions and singleton derived units

The cohomology of the bounded-below right-derived functor on an object in
degree zero is computed by its chosen injective resolution, extended from
natural to integer degrees. The comparison and the map
`F ⟶ single n ⋙ R⁺F ⋙ Hⁿ` use the same resolution, the derived unit
and the support-degree cohomology identification.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [EnoughInjectives C]

/-- The descent of a morphism to the chosen injective resolutions, packaged as a morphism of
injective resolutions. -/
noncomputable def descHom {X Y : C} (f : X ⟶ Y) :
    InjectiveResolution.Hom (injectiveResolution X) (injectiveResolution Y) f where
  hom := InjectiveResolution.desc f _ _
  ι_f_zero_comp_hom_f_zero := by
    have h := congrArg
      (fun a : (CochainComplex.single₀ C).obj X ⟶ (injectiveResolution Y).cocomplex => a.f 0)
      (InjectiveResolution.desc_commutes f (injectiveResolution Y) (injectiveResolution X))
    have hl : ((injectiveResolution X).ι ≫
        InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)).f 0 =
      (injectiveResolution X).ι.f 0 ≫
        (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)).f 0 := rfl
    have hr : ((CochainComplex.single₀ C).map f ≫ (injectiveResolution Y).ι).f 0 =
        ((CochainComplex.single₀ C).map f).f 0 ≫ (injectiveResolution Y).ι.f 0 := rfl
    exact hl.symm.trans (h.trans hr)

/-- The chosen injective resolution, extended by zero to a complex indexed by `ℤ` and read in
the homotopy category. -/
noncomputable def resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  injectiveResolutions C ⋙ embeddingUpNat.extendHomotopyFunctor C

lemma resH_obj (X : C) : resH.obj X =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (injectiveResolution X).cochainComplex := rfl

/-- The canonical map from `X` placed in degree `0` to its extended injective resolution. -/
noncomputable def resUnit : HomotopyCategory.singleFunctor C 0 ⟶ resH where
  app X := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι'
  naturality {X Y} f :=
    have h : (injectiveResolution X).ι' ≫ (descHom f).hom' =
        (CochainComplex.singleFunctor C 0).map f ≫ (injectiveResolution Y).ι' :=
      InjectiveResolution.Hom.ι'_comp_hom' (descHom f)
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map h.symm).trans
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _))

lemma resH_obj_mem (X : C) : HomotopyCategory.plus C (resH.obj X) := by
  rw [resH_obj, HomotopyCategory.plus_quotient_obj_iff]
  exact ⟨0, inferInstance⟩

/-- The extended injective resolution, read in the bounded below homotopy category. -/
noncomputable def resPlus : C ⥤ HomotopyCategory.Plus C :=
  (HomotopyCategory.plus C).lift resH resH_obj_mem

/-- `resPlus` followed by the inclusion of the bounded below complexes is `resH`. -/
noncomputable def resPlusCompιIso :
    resPlus ⋙ HomotopyCategory.Plus.ι C ≅ (resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ)) :=
  Iso.refl _

instance injective_resPlus_obj_X (X : C) (n : ℤ) : Injective ((resPlus.obj X).obj.as.X n) :=
  inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))

section

variable [HasDerivedCategory.{w} C]

instance isIso_Qh_map_resUnit_app (X : C) :
    IsIso (DerivedCategory.Qh.map (resUnit.app (C := C) X)) :=
  have h : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι')) := by
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  h

instance isIso_whiskerRight_resUnit :
    IsIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) :=
  have : ∀ X : C,
      IsIso ((Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh).app X) :=
    fun X ↦ isIso_Qh_map_resUnit_app X
  NatIso.isIso_of_isIso_app _

/-- In the bounded below derived category, `X` placed in degree `0` is its extended injective
resolution. -/
noncomputable def singleIsoResPlusQh :
    DerivedCategory.Plus.singleFunctor C 0 ≅ resPlus ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.Plus.singleFunctorιIso C 0 ≪≫
      DerivedCategory.singleFunctorIsoCompQh C 0 ≪≫
      asIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) ≪≫
      (Functor.isoWhiskerRight (resPlusCompιIso (C := C)) DerivedCategory.Qh).symm ≪≫
      (Functor.isoWhiskerLeft resPlus (DerivedCategory.Plus.QhCompιIsoιCompQh C)).symm)

end

section

variable [HasDerivedCategory.{w'} D]

/-- Homology on the bounded below derived category, computed on the homotopy category. -/
noncomputable def plusHomologyIso (n : ℤ) :
    DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      HomotopyCategory.Plus.ι D ⋙ HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh D)
      (DerivedCategory.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι D)
      (DerivedCategory.homologyFunctorFactorsh D n)

end

variable (F : C ⥤ D) [F.Additive] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

instance isIso_whiskerLeft_resPlus_unit :
    IsIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith) :=
  have : ∀ X : C,
      IsIso ((Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith).app X) :=
    fun X ↦ inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnith.app (resPlus.obj X)))
  NatIso.isIso_of_isIso_app _

/-- On the extended injective resolutions the unit of the right derived functor is invertible:
`F` computes `RF` there. -/
noncomputable def resDerivedIso :
    resPlus ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      resPlus ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus :=
  asIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith)

/-- `F.mapHomotopyCategoryPlus` is induced by `F.mapHomotopyCategory`. -/
noncomputable def mapPlusCompιIso :
    F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) :=
  Iso.refl _

/-- **The `ℤ`-indexed right derived functor on an injective resolution.** `R ⁿ F` is the
degree-`n` homology of `F` applied to the extended chosen injective resolution. -/
noncomputable def rightDerivedPlusIsoRes (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (singleIsoResPlusQh (C := C))
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.isoWhiskerRight (resDerivedIso F).symm
      (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft (resPlus ⋙ F.mapHomotopyCategoryPlus)
      (plusHomologyIso (D := D) n) ≪≫
    Functor.isoWhiskerLeft resPlus (Functor.isoWhiskerRight (mapPlusCompιIso F)
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n)) ≪≫
    Functor.isoWhiskerRight (resPlusCompιIso (C := C))
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n)

/-- **Mathlib's `ℕ`-indexed right derived functor on an injective resolution.** -/
noncomputable def rightDerivedIsoRes (n : ℕ) :
    F.rightDerived n ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ) :=
  Functor.isoWhiskerLeft (injectiveResolutions C)
      (Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℕ))
        (HomotopyCategory.extendHomologyFunctorIso embeddingUpNat n (n : ℤ)
          (rfl : embeddingUpNat.f n = (n : ℤ))).symm) ≪≫
    Functor.isoWhiskerLeft (injectiveResolutions C)
      (Functor.isoWhiskerRight (F.mapHomotopyCategoryExtendIso embeddingUpNat)
        (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)))

/-- **The comparison of the two indexings of the right derived functors.** -/
noncomputable def rightDerivedIso (n : ℕ) :
    F.rightDerived n ≅ (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (n : ℤ)) :=
  rightDerivedIsoRes F n ≪≫ (rightDerivedPlusIsoRes F (n : ℤ)).symm

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- A singleton complex in the bounded-below derived category is its image
through the homotopy quotient. -/
def singleQhIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ≅
      HomotopyCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.singleFunctorIsoCompQh C n)

/-- An additive functor commutes with singleton complexes on homotopy categories. -/
def mapHomotopySingleIso (n : ℤ) :
    HomotopyCategory.singleFunctor C n ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      F ⋙ HomotopyCategory.singleFunctor D n :=
  isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D n).symm

/-- An additive functor commutes with singleton complexes in the bounded-below homotopy category. -/
def mapHomotopyPlusSingleIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D n :=
  Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
    (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
        F.mapHomotopyCategoryPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C n)
        (F.mapHomotopyCategory (ComplexShape.up ℤ)) ≪≫
      mapHomotopySingleIso F n ≪≫
      isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D n).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The mapped singleton has the derived singleton of the mapped coefficient object. -/
def mapSingleQhIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ≅ F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomotopyPlusSingleIso F n) DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleQhIso (C := D) n).symm

/-- The cohomology of a singleton in its support degree is its coefficient object. -/
def singleHomologyIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      𝟭 D :=
  DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n

/-- The source of the derived singleton unit, identified with the mapped coefficient object. -/
def singleUnitSourceIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapSingleQhIso F n) (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleHomologyIso (D := D) n) ≪≫ F.rightUnitor

/-- The target of the derived singleton unit, identified with the cohomology
of the derived singleton. -/
def singleUnitTargetIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (singleQhIso (C := C) n).symm F.rightDerivedFunctorPlus)
      (DerivedCategory.Plus.homologyFunctor D n) ≪≫ Functor.associator _ _ _

omit [EnoughInjectives C] in
/-- A natural transformation invertible on the two terms of a preserved kernel
fork is invertible on its kernel. -/
theorem isIso_app_of_kernelFork {G₁ G₂ : C ⥤ D}
    [G₁.PreservesZeroMorphisms] [G₂.PreservesZeroMorphisms]
    {X Y₀ Y₁ : C} {f : X ⟶ Y₀} {g : Y₀ ⟶ Y₁} (h : f ≫ g = 0)
    [PreservesLimit (Limits.parallelPair g 0) G₁]
    [PreservesLimit (Limits.parallelPair g 0) G₂]
    (η : G₁ ⟶ G₂) (hf : Limits.IsLimit (Limits.KernelFork.ofι f h))
    [IsIso (η.app Y₀)] [IsIso (η.app Y₁)] : IsIso (η.app X) := by
  have k₁ := Limits.KernelFork.mapIsLimit _ hf G₁
  have k₂ := Limits.KernelFork.mapIsLimit _ hf G₂
  have hnat : CategoryTheory.inv (η.app Y₀) ≫ G₁.map g =
      G₂.map g ≫ CategoryTheory.inv (η.app Y₁) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← η.naturality g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hz : (G₂.map f ≫ CategoryTheory.inv (η.app Y₀)) ≫ G₁.map g = 0 := by
    rw [Category.assoc, hnat, ← Category.assoc, ← G₂.map_comp, h, G₂.map_zero, Limits.zero_comp]
  have hl : k₁.lift (Limits.KernelFork.ofι _ hz) ≫ G₁.map f =
      G₂.map f ≫ CategoryTheory.inv (η.app Y₀) :=
    k₁.fac (Limits.KernelFork.ofι _ hz) Limits.WalkingParallelPair.zero
  refine ⟨k₁.lift (Limits.KernelFork.ofι _ hz), ?_, ?_⟩
  · refine Limits.Fork.IsLimit.hom_ext k₁ ?_
    dsimp
    rw [Category.assoc, hl, ← Category.assoc, ← η.naturality f, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · refine Limits.Fork.IsLimit.hom_ext k₂ ?_
    dsimp
    rw [Category.assoc, ← η.naturality f, ← Category.assoc, hl, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The unit on a singleton, read on its coefficient object through the
singleton and cohomology identifications. -/
def singleUnit (n : ℤ) :
    F ⟶ DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n :=
  (singleUnitSourceIso F n).inv ≫
    whiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
      (whiskerRight F.rightDerivedFunctorPlusUnith (DerivedCategory.Plus.homologyFunctor D n)) ≫
    (singleUnitTargetIso F n).hom

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle
