/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveModelUnitAgreement
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Canonical unbounded derivation with derived coefficient targets

Assume the source category is Grothendieck abelian, so every cochain complex has
a K-injective resolution. Quotient and homology isomorphisms identify cohomology
of the coefficient complex with cohomology in the derived coefficient category.
The total right-derived unit and a quasi-isomorphism to a K-injective model give
the model computation and its cohomology-unit equation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC uD vD wG wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [IsGrothendieckAbelian.{wG} C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "qC" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "qD" => HomotopyCategory.quotient D (ComplexShape.up ℤ)
local notation "LC" => (DerivedCategory.Qh :
  HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh :
  HomotopyCategory D (ComplexShape.up ℤ) ⥤ DerivedCategory D)
local notation "Fh" => F.mapHomotopyCategory (ComplexShape.up ℤ)
local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C (Fh ⋙ LD)
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C (Fh ⋙ LD)

/-- The coefficient cohomology is computed through homotopy
and derived localization factors, at every integer degree. -/
def canonicalDerivedCoefficientCohomologyFactors (n : ℤ) :
    qC ⋙ (Fh ⋙ LD ⋙ DerivedCategory.homologyFunctor D n) ≅
      Fc ⋙ HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Fc
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso D) _ ≪≫
        DerivedCategory.homologyFunctorFactors D n)

/-- The canonical universal unit on cohomology of the original complex. -/
def canonicalDerivedCoefficientCohomologyUnit (K : CochainComplex C ℤ) (n : ℤ) :
    ((Fc).obj K).homology n ⟶
      (DerivedCategory.homologyFunctor D n).obj ((RF).obj ((LC).obj ((qC).obj K))) :=
  ((canonicalDerivedCoefficientCohomologyFactors F n).app K).inv ≫
    (DerivedCategory.homologyFunctor D n).map ((ηF).app ((qC).obj K))

/-- The same supplied quasi-isomorphism to a K-injective model computes the
full canonical unbounded derived functor in the derived coefficient category. -/
def canonicalRightDerivedCoefficientModelCohomologyIso
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] (n : ℤ) :
    ((Fc).obj I).homology n ≅
      (DerivedCategory.homologyFunctor D n).obj ((RF).obj ((LC).obj ((qC).obj K))) :=
  ((canonicalDerivedCoefficientCohomologyFactors F n).app I).symm ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso
      (rightDerivedKInjectiveModelIso (Fh ⋙ LD) LC RF ηF u)

/-- The literal mapped model unit followed by model comparison is the
canonical derived coefficient unit on cohomology. -/
@[reassoc]
theorem canonicalRightDerivedCoefficientModelCohomologyIso_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] (n : ℤ) :
    HomologicalComplex.homologyMap ((Fc).map u) n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom =
      canonicalDerivedCoefficientCohomologyUnit F K n := by
  let H := DerivedCategory.homologyFunctor D n
  let e := canonicalDerivedCoefficientCohomologyFactors F n
  let μ := rightDerivedKInjectiveModelIso (Fh ⋙ LD) LC RF ηF u
  have hn : HomologicalComplex.homologyMap ((Fc).map u) n ≫ e.inv.app I =
      e.inv.app K ≫ H.map ((Fh ⋙ LD).map ((qC).map u)) := by
    have h := e.inv.naturality u
    change HomologicalComplex.homologyMap ((Fc).map u) n ≫ e.inv.app I =
      e.inv.app K ≫ H.map ((Fh ⋙ LD).map ((qC).map u)) at h
    exact h
  have hu := rightDerivedKInjectiveModelIso_unit (Fh ⋙ LD) LC RF ηF u
  change HomologicalComplex.homologyMap ((Fc).map u) n ≫
      (e.inv.app I ≫ H.map μ.hom) = e.inv.app K ≫ H.map ((ηF).app ((qC).obj K))
  calc
    _ = (HomologicalComplex.homologyMap ((Fc).map u) n ≫ e.inv.app I) ≫ H.map μ.hom :=
      (Category.assoc _ _ _).symm
    _ = (e.inv.app K ≫ H.map ((Fh ⋙ LD).map ((qC).map u))) ≫ H.map μ.hom :=
      congrArg (fun k => k ≫ H.map μ.hom) hn
    _ = e.inv.app K ≫ H.map ((Fh ⋙ LD).map ((qC).map u) ≫ μ.hom) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun k => e.inv.app K ≫ k)
          (H.map_comp ((Fh ⋙ LD).map ((qC).map u)) μ.hom).symm)
    _ = _ := congrArg (fun k => e.inv.app K ≫ H.map k) hu

/-- An commuting model-unit square gives cohomology naturality of
the canonical derived-coefficient comparison in every integer degree. -/
@[reassoc]
theorem canonicalRightDerivedCoefficientModelCohomologyIso_naturality
    {K K' I J : CochainComplex C ℤ} (f : K ⟶ K') (t : I ⟶ J)
    (u : K ⟶ I) (v : K' ⟶ J) [QuasiIso u] [QuasiIso v]
    [I.IsKInjective] [J.IsKInjective] (h : u ≫ t = f ≫ v) (n : ℤ) :
    HomologicalComplex.homologyMap ((Fc).map t) n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom =
      (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom ≫
        (DerivedCategory.homologyFunctor D n).map ((RF).map ((LC).map ((qC).map f))) := by
  let H := DerivedCategory.homologyFunctor D n
  let e := canonicalDerivedCoefficientCohomologyFactors F n
  let μ := rightDerivedKInjectiveModelIso (Fh ⋙ LD) LC RF ηF u
  let ν := rightDerivedKInjectiveModelIso (Fh ⋙ LD) LC RF ηF v
  have hn : HomologicalComplex.homologyMap ((Fc).map t) n ≫ e.inv.app J =
      e.inv.app I ≫ H.map ((Fh ⋙ LD).map ((qC).map t)) := by
    have h := e.inv.naturality t
    change HomologicalComplex.homologyMap ((Fc).map t) n ≫ e.inv.app J =
      e.inv.app I ≫ H.map ((Fh ⋙ LD).map ((qC).map t)) at h
    exact h
  have hm := rightDerivedKInjectiveModelIso_naturality (Fh ⋙ LD) LC RF ηF f t u v h
  change HomologicalComplex.homologyMap ((Fc).map t) n ≫
      (e.inv.app J ≫ H.map ν.hom) =
    (e.inv.app I ≫ H.map μ.hom) ≫ H.map ((RF).map ((LC).map ((qC).map f)))
  calc
    _ = (HomologicalComplex.homologyMap ((Fc).map t) n ≫ e.inv.app J) ≫ H.map ν.hom :=
      (Category.assoc _ _ _).symm
    _ = (e.inv.app I ≫ H.map ((Fh ⋙ LD).map ((qC).map t))) ≫ H.map ν.hom :=
      congrArg (fun k => k ≫ H.map ν.hom) hn
    _ = e.inv.app I ≫ H.map ((Fh ⋙ LD).map ((qC).map t) ≫ ν.hom) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun k => e.inv.app I ≫ k)
          (H.map_comp ((Fh ⋙ LD).map ((qC).map t)) ν.hom).symm)
    _ = e.inv.app I ≫ H.map (μ.hom ≫ (RF).map ((LC).map ((qC).map f))) :=
      congrArg (fun k => e.inv.app I ≫ H.map k) hm
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

end CategoryTheory.Functor
