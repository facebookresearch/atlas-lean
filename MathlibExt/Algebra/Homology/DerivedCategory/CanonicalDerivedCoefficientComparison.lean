/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalShiftedUpperTailModels
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# Coefficient maps and the actual canonical derived units

A natural transformation of additive coefficient functors induces the native
right-derived natural transformation between their existing total functors.
Its universal factorization preserves the actual homotopy and cochain units.
The same factorization compares computation on an actual K-injective model.

The bounded-to-total comparison is the existing natural isomorphism. Its unit
factorization earns shift compatibility and coefficient naturality. Neither
exactness of a coefficient functor nor invertibility of a mapped augmentation
is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "qD" => HomotopyCategory.quotient D (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ LD
local notation "Gh" => G.mapHomotopyCategory (.up ℤ) ⋙ LD
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Gh
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh
local notation "ηG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Gh
local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "PD" => (DerivedCategory.Plus.ι : DerivedCategory.Plus D ⥤ DerivedCategory D)
local notation "QC" => (DerivedCategory.Plus.Qh :
  HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C)

/-- The native derived natural transformation between the existing total functors. -/
def canonicalTotalRightDerivedCoefficientMap : RF ⟶ RG :=
  Functor.rightDerivedNatTrans RF RG ηF ηG (HomotopyCategory.quasiIso C (.up ℤ))
    (Functor.whiskerRight (τ.mapHomotopyCategory (.up ℤ)) LD)

instance canonicalTotalRightDerivedCoefficientMap_commShift :
    τ.canonicalTotalRightDerivedCoefficientMap.CommShift ℤ := by
  dsimp only [canonicalTotalRightDerivedCoefficientMap]
  infer_instance

/-- The coefficient transformation commutes with the actual universal homotopy units. -/
@[reassoc]
theorem canonicalTotalRightDerivedCoefficientMap_unit (K : HomotopyCategory C (.up ℤ)) :
    ηF.app K ≫ τ.canonicalTotalRightDerivedCoefficientMap.app (LC.obj K) =
      LD.map ((τ.mapHomotopyCategory (.up ℤ)).app K) ≫ ηG.app K :=
  Functor.rightDerivedNatTrans_app RF RG ηF ηG
    (HomotopyCategory.quasiIso C (.up ℤ))
    (Functor.whiskerRight (τ.mapHomotopyCategory (.up ℤ)) LD) K

/-- The same transformation preserves the original cochain units and their native charts. -/
@[reassoc]
theorem canonicalTotalRightDerivedComplexUnit_coefficient_naturality
    (K : CochainComplex C ℤ) :
    DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app K) ≫
        G.canonicalTotalRightDerivedComplexUnit K =
      F.canonicalTotalRightDerivedComplexUnit K ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app (DerivedCategory.Q.obj K) := by
  let χ := (DerivedCategory.quotientCompQhIso C).hom.app K
  have hn := (DerivedCategory.quotientCompQhIso D).inv.naturality
    ((τ.mapHomologicalComplex (.up ℤ)).app K)
  have hu := τ.canonicalTotalRightDerivedCoefficientMap_unit (qC.obj K)
  have ht := τ.canonicalTotalRightDerivedCoefficientMap.naturality χ
  dsimp only [Functor.canonicalTotalRightDerivedComplexUnit]
  rw [← Category.assoc, hn]
  change (DerivedCategory.quotientCompQhIso D).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
    LD.map ((τ.mapHomotopyCategory (.up ℤ)).app (qC.obj K)) ≫
      ηG.app (qC.obj K) ≫ RG.map χ = _
  rw [← Category.assoc (LD.map ((τ.mapHomotopyCategory (.up ℤ)).app (qC.obj K)))
      (ηG.app (qC.obj K)) (RG.map χ), ← hu,
    Category.assoc (ηF.app (qC.obj K))
      (τ.canonicalTotalRightDerivedCoefficientMap.app (LC.obj (qC.obj K))) (RG.map χ), ← ht]
  simp only [Category.assoc]

/-- The literal shift-then-truncation unit retains coefficient naturality. -/
@[reassoc]
theorem canonicalShiftedUpperTailComplexUnit_coefficient_naturality
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app
        ((CochainComplex.shiftedUpperTruncationFunctor C s b).obj A)) ≫
        G.canonicalShiftedUpperTailComplexUnit A s b =
      F.canonicalShiftedUpperTailComplexUnit A s b ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj
            (DerivedCategory.Q.obj A)) := by
  dsimp only [Functor.canonicalShiftedUpperTailComplexUnit]
  rw [← Category.assoc, canonicalTotalRightDerivedComplexUnit_coefficient_naturality,
    Category.assoc, τ.canonicalTotalRightDerivedCoefficientMap.naturality]
  simp only [Category.assoc]

/-- Computation on the same actual K-injective model is natural in coefficients. -/
@[reassoc]
theorem rightDerivedKInjectiveModelIso_coefficient_naturality
    {A I : CochainComplex C ℤ} (u : A ⟶ I) [QuasiIso u] [I.IsKInjective] :
    LD.map ((τ.mapHomotopyCategory (.up ℤ)).app (qC.obj I)) ≫
        (Functor.rightDerivedKInjectiveModelIso Gh LC RG ηG u).hom =
      (Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF u).hom ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app (LC.obj (qC.obj A)) := by
  let e := Localization.isoOfHom LC (HomotopyCategory.quasiIso C (.up ℤ))
    (qC.map u) (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  let eG := RG.mapIso e
  apply (cancel_mono eG.hom).1
  calc
    (LD.map ((τ.mapHomotopyCategory (.up ℤ)).app (qC.obj I)) ≫
        (Functor.rightDerivedKInjectiveModelIso Gh LC RG ηG u).hom) ≫ eG.hom =
      LD.map ((τ.mapHomotopyCategory (.up ℤ)).app (qC.obj I)) ≫ ηG.app (qC.obj I) := by
        rw [Category.assoc, Functor.rightDerivedKInjectiveModelIso_localized_unit]
    _ = ηF.app (qC.obj I) ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app (LC.obj (qC.obj I)) :=
      (τ.canonicalTotalRightDerivedCoefficientMap_unit (qC.obj I)).symm
    _ = ((Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF u).hom ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app (LC.obj (qC.obj A))) ≫ eG.hom := by
      rw [Category.assoc, ← τ.canonicalTotalRightDerivedCoefficientMap.naturality,
        ← Category.assoc, Functor.rightDerivedKInjectiveModelIso_localized_unit]

/-- The existing bounded-to-total comparison commutes with coefficient changes. -/
@[reassoc]
theorem canonicalBoundedTotalComparison_coefficient_naturality :
    Functor.whiskerRight τ.rightDerivedFunctorPlus PD ≫ G.rightDerivedFunctorPlusTotalIso.hom =
      F.rightDerivedFunctorPlusTotalIso.hom ≫
        Functor.whiskerLeft PC τ.canonicalTotalRightDerivedCoefficientMap := by
  apply Functor.rightDerived_ext (F.rightDerivedFunctorPlus ⋙ PD)
    F.rightDerivedFunctorPlusInclusionUnit (HomotopyCategory.Plus.quasiIso C) _ _ _
  ext K
  dsimp only [comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [Functor.rightDerivedFunctorPlusInclusionUnit_app]
  calc
    PD.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        PD.map (τ.rightDerivedFunctorPlus.app (QC.obj K)) ≫
        G.rightDerivedFunctorPlusTotalIso.hom.app (QC.obj K) =
      PD.map (F.rightDerivedFunctorPlusUnith.app K ≫
        τ.rightDerivedFunctorPlus.app (QC.obj K)) ≫
          G.rightDerivedFunctorPlusTotalIso.hom.app (QC.obj K) := by
      rw [PD.map_comp, Category.assoc]
    _ = PD.map (DerivedCategory.Plus.Qh.map (τ.mapHomotopyCategoryPlus.app K)) ≫
        (PD.map (G.rightDerivedFunctorPlusUnith.app K) ≫
          G.rightDerivedFunctorPlusTotalIso.hom.app (QC.obj K)) := by
      rw [τ.rightDerivedFunctorPlus_fach_app, PD.map_comp, Category.assoc]
    _ = LD.map ((τ.mapHomotopyCategory (.up ℤ)).app K.obj) ≫ ηG.app K.obj := by
      rw [G.rightDerivedFunctorPlusTotalIso_unit_app]
      rfl
    _ = ηF.app K.obj ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app (LC.obj K.obj) :=
      (τ.canonicalTotalRightDerivedCoefficientMap_unit K.obj).symm
    _ = PD.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        F.rightDerivedFunctorPlusTotalIso.hom.app (QC.obj K) ≫
          τ.canonicalTotalRightDerivedCoefficientMap.app (PC.obj (QC.obj K)) := by
      rw [← Category.assoc, F.rightDerivedFunctorPlusTotalIso_unit_app]

/-- Component form reads the same actual coefficient map on a bounded derived input. -/
@[reassoc]
theorem canonicalBoundedTotalComparison_coefficient_naturality_app
    (K : DerivedCategory.Plus C) :
    PD.map (τ.rightDerivedFunctorPlus.app K) ≫
        G.rightDerivedFunctorPlusTotalIso.hom.app K =
      F.rightDerivedFunctorPlusTotalIso.hom.app K ≫
        τ.canonicalTotalRightDerivedCoefficientMap.app K.obj :=
  congr_app τ.canonicalBoundedTotalComparison_coefficient_naturality K

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh

/-- Shift compatibility of the existing comparison follows from its actual unit equation. -/
instance canonicalBoundedTotalComparison_commShift :
    NatTrans.CommShift F.rightDerivedFunctorPlusTotalIso.hom ℤ := by
  letI : NatTrans.CommShift F.rightDerivedFunctorPlusInclusionUnit ℤ := by
    dsimp only [rightDerivedFunctorPlusInclusionUnit]
    infer_instance
  letI : NatTrans.CommShift (F.rightDerivedFunctorRestrictionUnit RF ηF) ℤ := by
    dsimp only [rightDerivedFunctorRestrictionUnit]
    infer_instance
  apply NatTrans.CommShift.of_isRightDerivedFunctor F.rightDerivedFunctorPlusInclusionUnit
    (F.rightDerivedFunctorRestrictionUnit RF ηF) (𝟙 _)
    (HomotopyCategory.Plus.quasiIso C)
  simpa only [Category.id_comp, rightDerivedFunctorPlusTotalIso,
    HomotopyCategory.KInjectiveResolution.totalRightDerived,
    HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit,
    HomotopyCategory.KInjectiveResolution.weakEquivalences] using
      F.rightDerivedFunctorPlusUnboundedIso_unit
        (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C)) RF ηF

end CategoryTheory.Functor
