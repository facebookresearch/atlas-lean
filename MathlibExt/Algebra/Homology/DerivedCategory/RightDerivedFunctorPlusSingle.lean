/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua

Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Homology/DerivedIndexing/Basic.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean,
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomotopy
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Right-derived functors on single objects

Both the ordinary right-derived functor and the bounded-below derived functor
are computed on the same actual injective resolution. Extension by zero and
its natural homology comparison identify the two degree conventions. The
comparison is natural in the input object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [EnoughInjectives C]

/-- The descent of a morphism to the chosen injective resolutions, packaged as a morphism of
injective resolutions. -/
private noncomputable def descHom {X Y : C} (f : X ⟶ Y) :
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
private noncomputable def resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  injectiveResolutions C ⋙ embeddingUpNat.extendHomotopyFunctor C

private lemma resH_obj (X : C) : resH.obj X =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (injectiveResolution X).cochainComplex := rfl

/-- The canonical map from `X` placed in degree `0` to its extended injective resolution. -/
private noncomputable def resUnit : HomotopyCategory.singleFunctor C 0 ⟶ resH where
  app X := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι'
  naturality {X Y} f :=
    have h : (injectiveResolution X).ι' ≫ (descHom f).hom' =
        (CochainComplex.singleFunctor C 0).map f ≫ (injectiveResolution Y).ι' :=
      InjectiveResolution.Hom.ι'_comp_hom' (descHom f)
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map h.symm).trans
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _))

private lemma resH_obj_mem (X : C) : HomotopyCategory.plus C (resH.obj X) := by
  rw [resH_obj, HomotopyCategory.plus_quotient_obj_iff]
  exact ⟨0, inferInstance⟩

/-- The extended injective resolution, read in the bounded below homotopy category. -/
private noncomputable def resPlus : C ⥤ HomotopyCategory.Plus C :=
  (HomotopyCategory.plus C).lift resH resH_obj_mem

/-- `resPlus` followed by the inclusion of the bounded below complexes is `resH`. -/
private noncomputable def resPlusCompιIso :
    resPlus ⋙ HomotopyCategory.Plus.ι C ≅ (resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ)) :=
  Iso.refl _

private instance injective_resPlus_obj_X (X : C) (n : ℤ) : Injective ((resPlus.obj X).obj.as.X n) :=
  inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))

section

variable [HasDerivedCategory.{w} C]

private instance isIso_Qh_map_resUnit_app (X : C) :
    IsIso (DerivedCategory.Qh.map (resUnit.app (C := C) X)) :=
  have h : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι')) := by
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  h

private instance isIso_whiskerRight_resUnit :
    IsIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) :=
  have : ∀ X : C,
      IsIso ((Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh).app X) :=
    fun X ↦ isIso_Qh_map_resUnit_app X
  NatIso.isIso_of_isIso_app _

/-- In the bounded below derived category, `X` placed in degree `0` is its extended injective
resolution. -/
private noncomputable def singleIsoResPlusQh :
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
private noncomputable def plusHomologyIso (n : ℤ) :
    DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      HomotopyCategory.Plus.ι D ⋙ HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh D)
      (DerivedCategory.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι D)
      (DerivedCategory.homologyFunctorFactorsh D n)

end

variable (F : C ⥤ D) [F.Additive] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

private instance isIso_whiskerLeft_resPlus_unit :
    IsIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith) :=
  have : ∀ X : C,
      IsIso ((Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith).app X) :=
    fun X ↦ inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnith.app (resPlus.obj X)))
  NatIso.isIso_of_isIso_app _

/-- On the extended injective resolutions the unit of the right derived functor is invertible:
`F` computes `RF` there. -/
private noncomputable def resDerivedIso :
    resPlus ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      resPlus ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus :=
  asIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith)

/-- `F.mapHomotopyCategoryPlus` is induced by `F.mapHomotopyCategory`. -/
private noncomputable def mapPlusCompιIso :
    F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) :=
  Iso.refl _

section Steps

variable (n : ℤ)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₁ :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n) ≅ resPlus ⋙ (DerivedCategory.Plus.Qh ⋙
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) :=
  Functor.isoWhiskerRight (singleIsoResPlusQh (C := C))
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₂ :
    resPlus ⋙ (DerivedCategory.Plus.Qh ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) ≅
      resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n) :=
  Functor.isoWhiskerRight (resDerivedIso F).symm (DerivedCategory.Plus.homologyFunctor D n)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₃ :
    resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n) ≅
      resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerLeft (resPlus ⋙ F.mapHomotopyCategoryPlus) (plusHomologyIso (D := D) n)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₄ :
    resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) ≅
      resPlus ⋙ (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerLeft resPlus (Functor.isoWhiskerRight (mapPlusCompιIso F)
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n))

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₅ :
    resPlus ⋙ (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (resPlusCompιIso (C := C))
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n)

end Steps

/-- **The `ℤ`-indexed right derived functor on an injective resolution.** `R ⁿ F` is the
degree-`n` homology of `F` applied to the extended chosen injective resolution. -/
private noncomputable def rightDerivedPlusIsoRes (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  zStep₁ F n ≪≫ zStep₂ F n ≪≫ zStep₃ F n ≪≫ zStep₄ F n ≪≫ zStep₅ F n

section NatSteps

variable (n : ℕ)

/-- One step of the chain computing the `ℕ`-indexed right derived functor. -/
private noncomputable def nStep₁ :
    F.rightDerived n ≅ injectiveResolutions C ⋙ (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
      embeddingUpNat.extendHomotopyFunctor D ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)) :=
  Functor.isoWhiskerLeft (injectiveResolutions C)
    (Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℕ))
      (HomotopyCategory.extendHomologyFunctorIso embeddingUpNat n (n : ℤ)
        (rfl : embeddingUpNat.f n = (n : ℤ))).symm)

/-- One step of the chain computing the `ℕ`-indexed right derived functor. -/
private noncomputable def nStep₂ :
    injectiveResolutions C ⋙ (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
        embeddingUpNat.extendHomotopyFunctor D ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ) :=
  Functor.isoWhiskerLeft (injectiveResolutions C)
    (Functor.isoWhiskerRight (F.mapHomotopyCategoryExtendIso embeddingUpNat)
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)))

end NatSteps

/-- **Mathlib's `ℕ`-indexed right derived functor on an injective resolution.** -/
private noncomputable def rightDerivedIsoRes (n : ℕ) :
    F.rightDerived n ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ) :=
  nStep₁ F n ≪≫ nStep₂ F n

/-- **The comparison of the two indexings of the right derived functors.** -/
private noncomputable def rightDerivedIso (n : ℕ) :
    F.rightDerived n ≅ (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (n : ℤ)) :=
  rightDerivedIsoRes F n ≪≫ (rightDerivedPlusIsoRes F (n : ℤ)).symm


end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The degree-`n` cohomology of the bounded-below right-derived functor on a single object
is the ordinary `n`th right-derived functor, naturally in the object. -/
def rightDerivedFunctorPlusSingleIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅
      F.rightDerived n := by
  let k : ℤ := (n : ℤ)
  let descHom {X Y : C} (f : X ⟶ Y) :
      InjectiveResolution.Hom (injectiveResolution X) (injectiveResolution Y) f :=
    { hom := InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)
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
        exact hl.symm.trans (h.trans hr) }
  let resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
    injectiveResolutions C ⋙ embeddingUpNat.extendHomotopyFunctor C
  let resH_obj (X : C) : resH.obj X =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        (injectiveResolution X).cochainComplex := rfl
  let resUnit : HomotopyCategory.singleFunctor C 0 ⟶ resH :=
    { app X := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι'
      naturality {X Y} f :=
        have h : (injectiveResolution X).ι' ≫ (descHom f).hom' =
            (CochainComplex.singleFunctor C 0).map f ≫ (injectiveResolution Y).ι' :=
          InjectiveResolution.Hom.ι'_comp_hom' (descHom f)
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _).symm.trans
          ((congrArg (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map h.symm).trans
            ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _)) }
  let resH_obj_mem (X : C) : HomotopyCategory.plus C (resH.obj X) := by
    rw [resH_obj, HomotopyCategory.plus_quotient_obj_iff]
    exact ⟨0, inferInstance⟩
  let resPlus : C ⥤ HomotopyCategory.Plus C :=
    (HomotopyCategory.plus C).lift resH resH_obj_mem
  let resPlusCompιIso :
      resPlus ⋙ HomotopyCategory.Plus.ι C ≅ (resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ)) :=
    Iso.refl _
  letI (X : C) (j : ℤ) : Injective ((resPlus.obj X).obj.as.X j) :=
    inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X j))
  letI (X : C) : IsIso (DerivedCategory.Qh.map (resUnit.app X)) := by
    change IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι'))
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  letI : ∀ X : C,
      IsIso ((Functor.whiskerRight resUnit DerivedCategory.Qh).app X) :=
    fun X => inferInstanceAs (IsIso (DerivedCategory.Qh.map (resUnit.app X)))
  letI : IsIso (Functor.whiskerRight resUnit DerivedCategory.Qh) :=
    NatIso.isIso_of_isIso_app _
  let singleIsoResPlusQh :
      DerivedCategory.Plus.singleFunctor C 0 ≅ resPlus ⋙ DerivedCategory.Plus.Qh :=
    Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.Plus.singleFunctorιIso C 0 ≪≫
        DerivedCategory.singleFunctorIsoCompQh C 0 ≪≫
        asIso (Functor.whiskerRight resUnit DerivedCategory.Qh) ≪≫
        (Functor.isoWhiskerRight resPlusCompιIso DerivedCategory.Qh).symm ≪≫
        (Functor.isoWhiskerLeft resPlus (DerivedCategory.Plus.QhCompιIsoιCompQh C)).symm)
  let plusHomologyIso :
      DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D k ≅
        HomotopyCategory.Plus.ι D ⋙ HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k :=
    Functor.isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh D)
        (DerivedCategory.homologyFunctor D k) ≪≫
      Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι D)
        (DerivedCategory.homologyFunctorFactorsh D k)
  letI : ∀ X : C,
      IsIso ((Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith).app X) :=
    fun X => inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnith.app (resPlus.obj X)))
  letI : IsIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith) :=
    NatIso.isIso_of_isIso_app _
  let resDerivedIso :
      resPlus ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
        resPlus ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus :=
    asIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith)
  let mapPlusCompιIso :
      F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
        HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) :=
    Iso.refl _
  let zStep₁ :
      (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D k) ≅ resPlus ⋙ (DerivedCategory.Plus.Qh ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D k) :=
    Functor.isoWhiskerRight singleIsoResPlusQh
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D k)
  let zStep₂ :
      resPlus ⋙ (DerivedCategory.Plus.Qh ⋙
          F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D k) ≅
        resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙
          DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D k) :=
    Functor.isoWhiskerRight (resDerivedIso).symm (DerivedCategory.Plus.homologyFunctor D k)
  let zStep₃ :
      resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙
          DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D k) ≅
        resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k) :=
    Functor.isoWhiskerLeft (resPlus ⋙ F.mapHomotopyCategoryPlus) plusHomologyIso
  let zStep₄ :
      resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k) ≅
        resPlus ⋙ (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k) :=
    Functor.isoWhiskerLeft resPlus (Functor.isoWhiskerRight (mapPlusCompιIso)
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k))
  let zStep₅ :
      resPlus ⋙ (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k) ≅
        resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k :=
    Functor.isoWhiskerRight resPlusCompιIso
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) k)
  let nStep₁ :
      F.rightDerived n ≅ injectiveResolutions C ⋙ (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
        embeddingUpNat.extendHomotopyFunctor D ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)) :=
    Functor.isoWhiskerLeft (injectiveResolutions C)
      (Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℕ))
        (HomotopyCategory.extendHomologyFunctorIso embeddingUpNat n (n : ℤ)
          (rfl : embeddingUpNat.f n = (n : ℤ))).symm)
  let nStep₂ :
      injectiveResolutions C ⋙ (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
          embeddingUpNat.extendHomotopyFunctor D ⋙
            HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)) ≅
        resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ) :=
    Functor.isoWhiskerLeft (injectiveResolutions C)
      (Functor.isoWhiskerRight (F.mapHomotopyCategoryExtendIso embeddingUpNat)
        (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)))
  exact (nStep₁ ≪≫ nStep₂ ≪≫
    (zStep₁ ≪≫ zStep₂ ≪≫ zStep₃ ≪≫ zStep₄ ≪≫ zStep₅).symm).symm

namespace RightDerivedFunctorPlusSingle

private def singleQhIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ≅
      HomotopyCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.singleFunctorIsoCompQh C n)

private def mapHomotopySingleIso (n : ℤ) :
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

private def mapHomotopyPlusSingleIso (n : ℤ) :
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

private def mapSingleQhIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ≅ F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomotopyPlusSingleIso F n) DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleQhIso (C := D) n).symm

private def singleHomologyIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      𝟭 D :=
  DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n

private def singleUnitSourceIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapSingleQhIso F n) (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleHomologyIso (D := D) n) ≪≫ F.rightUnitor

private def singleUnitTargetIso (n : ℤ) :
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

private theorem isIso_app_of_kernelFork {G₁ G₂ : C ⥤ D}
    [G₁.PreservesZeroMorphisms] [G₂.PreservesZeroMorphisms]
    {X Y₀ Y₁ : C} {f : X ⟶ Y₀} {g : Y₀ ⟶ Y₁} (h : f ≫ g = 0)
    [PreservesLimit (Limits.parallelPair g 0) G₁]
    [PreservesLimit (Limits.parallelPair g 0) G₂]
    (η : G₁ ⟶ G₂) (hf : Limits.IsLimit (Limits.KernelFork.ofι f h))
    [IsIso (η.app Y₀)] [IsIso (η.app Y₁)] : IsIso (η.app X) := by
  have k₁ := Limits.KernelFork.mapIsLimit _ hf G₁
  have k₂ := Limits.KernelFork.mapIsLimit _ hf G₂
  have hnat : CategoryTheory.inv (η.app Y₀) ≫ G₁.map g = G₂.map g ≫ CategoryTheory.inv (η.app Y₁) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← η.naturality g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hz : (G₂.map f ≫ CategoryTheory.inv (η.app Y₀)) ≫ G₁.map g = 0 := by
    rw [Category.assoc, hnat, ← Category.assoc, ← G₂.map_comp, h, G₂.map_zero, Limits.zero_comp]
  have hl : k₁.lift (Limits.KernelFork.ofι _ hz) ≫ G₁.map f = G₂.map f ≫ CategoryTheory.inv (η.app Y₀) :=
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

end RightDerivedFunctorPlusSingle

/-- The actual derived unit on a single object, expressed on the coefficient object by
the canonical single-functor and homology identifications. -/
def rightDerivedFunctorPlusSingleUnit (n : ℤ) :
    F ⟶ DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n := by
  let singleQhIsoC : DerivedCategory.Plus.singleFunctor C n ≅
      HomotopyCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Qh :=
    Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh C n)
  let singleQhIsoD : DerivedCategory.Plus.singleFunctor D n ≅
      HomotopyCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.Qh :=
    Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh D n)
  let mapHomotopySingleIso :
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
  let mapHomotopyPlusSingleIso :
      HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ≅
        F ⋙ HomotopyCategory.Plus.singleFunctor D n :=
    Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
      (Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
          F.mapHomotopyCategoryPlusCompι ≪≫
        (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C n)
          (F.mapHomotopyCategory (ComplexShape.up ℤ)) ≪≫
        mapHomotopySingleIso ≪≫
        isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D n).symm ≪≫
        (Functor.associator _ _ _).symm)
  let mapSingleQhIso :
      HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ⋙
          DerivedCategory.Plus.Qh ≅ F ⋙ DerivedCategory.Plus.singleFunctor D n :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (mapHomotopyPlusSingleIso) DerivedCategory.Plus.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft F singleQhIsoD.symm
  let singleHomologyIso :
      DerivedCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
        𝟭 D :=
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n
  let singleUnitSourceIso :
      HomotopyCategory.Plus.singleFunctor C n ⋙
          (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
            DerivedCategory.Plus.homologyFunctor D n ≅ F :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (mapSingleQhIso) (DerivedCategory.Plus.homologyFunctor D n) ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft F singleHomologyIso ≪≫ F.rightUnitor
  let singleUnitTargetIso :
      HomotopyCategory.Plus.singleFunctor C n ⋙
          (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
            DerivedCategory.Plus.homologyFunctor D n ≅
        DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor D n :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight
        ((Functor.associator _ _ _).symm ≪≫
          isoWhiskerRight singleQhIsoC.symm F.rightDerivedFunctorPlus)
        (DerivedCategory.Plus.homologyFunctor D n) ≪≫ Functor.associator _ _ _
  exact singleUnitSourceIso.inv ≫
    whiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
      (whiskerRight F.rightDerivedFunctorPlusUnith (DerivedCategory.Plus.homologyFunctor D n)) ≫
    singleUnitTargetIso.hom

/-- Left exactness makes the actual degree-zero derived-unit map invertible on single objects. -/
theorem isIso_rightDerivedFunctorPlusUnit_single_homology_zero [PreservesFiniteLimits F]
    (A : C) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))) := by
  let η := F.rightDerivedFunctorPlusSingleUnit 0
  let G := DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D 0
  let e : G ≅ F := F.rightDerivedFunctorPlusSingleIso 0 ≪≫ F.rightDerivedZeroIsoSelf
  letI : PreservesFiniteLimits G := Limits.preservesFiniteLimits_of_natIso e.symm
  have hinj (I : C) [Injective I] : IsIso (η.app I) := by
    have (n : ℤ) :
        Injective (((HomotopyCategory.Plus.singleFunctor C 0).obj I).obj.as.X n) := by
      change Injective (((CochainComplex.singleFunctor C 0).obj I).X n)
      infer_instance
    have hunit : IsIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj I)) := by infer_instance
    dsimp only [η, rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  let P := injectiveResolution A
  letI : Injective (P.cocomplex.X 0) := P.injective 0
  letI : Injective (P.cocomplex.X 1) := P.injective 1
  letI : IsIso (η.app (P.cocomplex.X 0)) := hinj _
  letI : IsIso (η.app (P.cocomplex.X 1)) := hinj _
  have hη : IsIso (η.app A) :=
    RightDerivedFunctorPlusSingle.isIso_app_of_kernelFork
      P.ι_f_zero_comp_complex_d η P.isLimitKernelFork
  let m := (DerivedCategory.Plus.homologyFunctor D 0).map
    (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))
  let a := (RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A
  let b := (RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0).hom.app A
  have hfac : η.app A = a ≫ m ≫ b := by
    dsimp only [η, rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    rfl
  letI : IsIso (a ≫ m ≫ b) := hfac ▸ hη
  letI : IsIso (m ≫ b) := IsIso.of_isIso_comp_left a (m ≫ b)
  exact IsIso.of_isIso_comp_right m b

/-- The coefficient-normalized degree-zero derived unit is invertible for a left exact functor. -/
theorem rightDerivedFunctorPlusSingleUnit_zero_isIso [PreservesFiniteLimits F] :
    IsIso (F.rightDerivedFunctorPlusSingleUnit 0) := by
  letI : ∀ A, IsIso ((F.rightDerivedFunctorPlusSingleUnit 0).app A) := by
    intro A
    letI := F.isIso_rightDerivedFunctorPlusUnit_single_homology_zero A
    dsimp only [rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app (F.rightDerivedFunctorPlusSingleUnit 0)

/-- Degree-zero derived sections of a single object, identified by the inverse of the actual
derived unit rather than by a separately chosen object comparison. -/
def rightDerivedFunctorPlusZeroIso [PreservesFiniteLimits F] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 ≅ F := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).symm

/-- The degree-zero identification inverts the actual coefficient-normalized derived unit. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_zeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ F.rightDerivedFunctorPlusZeroIso.hom = 𝟙 F := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).hom_inv_id

/-- The degree-zero singleton comparison with the ordinary right-derived functor, normalized
by the actual derived unit. -/
def rightDerivedFunctorPlusSingleZeroIso [PreservesFiniteLimits F] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 ≅ F.rightDerived 0 :=
  F.rightDerivedFunctorPlusZeroIso ≪≫ F.rightDerivedZeroIsoSelf.symm

/-- Under the unit-normalized singleton comparison the actual derived unit is the native
map to the ordinary degree-zero right-derived functor. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
        F.rightDerivedFunctorPlusSingleZeroIso.hom = F.toRightDerivedZero := by
  simp only [rightDerivedFunctorPlusSingleZeroIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, F.rightDerivedFunctorPlusSingleUnit_comp_zeroIso,
    Category.id_comp, rightDerivedZeroIsoSelf_inv]

end CategoryTheory.Functor
