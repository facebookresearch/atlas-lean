/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalCompositeFiniteCohomologicalAmplitude
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# Actual model computation of the native derived-composition comparison

The comparison from the total derived ordinary composite to sequential total
derivation is the native universal comparison. Its unit factorization is read
on the same homotopy objects. On an actual source K-injective model it is an
isomorphism when the first coefficient functor sends that model to a
K-injective intermediate complex. The actual factory augmentation transports
this computation to the original input.

Preservation of K-injective complexes earns comparison for all inputs. For a
bounded-below input, preservation of injective objects suffices: the actual
native bounded model has injective terms, and its termwise image is again a
bounded-below complex of injectives. These are structural hypotheses on the
coefficient functor, not supplied result isomorphisms or amplitude premises.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "LE" => (DerivedCategory.Qh : HomotopyCategory E (.up ℤ) ⥤ DerivedCategory E)
local notation "FH" => F.mapHomotopyCategory (.up ℤ)
local notation "GH" => G.mapHomotopyCategory (.up ℤ)
local notation "FGH" => (F ⋙ G).mapHomotopyCategory (.up ℤ)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C (FH ⋙ LD)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D (GH ⋙ LE)
local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C (FGH ⋙ LE)
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C (FH ⋙ LD)
local notation "ηG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit D (GH ⋙ LE)
local notation "ηFG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C (FGH ⋙ LE)
local notation "eFG" => mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)

/-- The existing native universal comparison for these actual total functors. -/
def canonicalRightDerivedCompositionMap : RFG ⟶ RF ⋙ RG :=
  natTransOfIsRightDerivedFunctorComp eFG LC LD LE
    (HomotopyCategory.quasiIso C (.up ℤ)) ηF ηG ηFG

/-- Its universal factorization preserves both actual intermediate units. -/
@[reassoc]
theorem canonicalRightDerivedCompositionMap_unit (K : HomotopyCategory C (.up ℤ)) :
    ηFG.app K ≫ (canonicalRightDerivedCompositionMap F G).app (LC.obj K) =
      LE.map (eFG.inv.app K) ≫ ηG.app (FH.obj K) ≫ RG.map (ηF.app K) :=
  comp_natTransOfIsRightDerivedFunctorComp_app eFG LC LD LE
    (HomotopyCategory.quasiIso C (.up ℤ)) ηF ηG ηFG K

/-- The same actual model computes comparison when its intermediate image is K-injective. -/
theorem canonicalRightDerivedCompositionMap_isIso_at_model
    (I : CochainComplex C ℤ) [I.IsKInjective]
    [((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (LC.obj (qC.obj I))) := by
  letI := isIso_rightDerivedUnit_app_of_isKInjective (FH ⋙ LD) LC RF ηF I
  letI := isIso_rightDerivedUnit_app_of_isKInjective (FGH ⋙ LE) LC RFG ηFG I
  letI := isIso_rightDerivedUnit_app_of_isKInjective (GH ⋙ LE) LD RG ηG
    ((F.mapHomologicalComplex (.up ℤ)).obj I)
  exact isIso_natTransOfIsRightDerivedFunctorComp_app eFG LC LD LE
    (HomotopyCategory.quasiIso C (.up ℤ)) ηF ηG ηFG (qC.obj I)

/-- An actual quasi-isomorphic augmentation transports model computation to its source. -/
theorem canonicalRightDerivedCompositionMap_isIso_of_model
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    [((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) := by
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  let χ := (DerivedCategory.quotientCompQhIso C).app I
  letI := canonicalRightDerivedCompositionMap_isIso_at_model F G I
  letI : IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj I)) :=
    IsIso.of_isIso_fac_left ((canonicalRightDerivedCompositionMap F G).naturality χ.hom)
  exact IsIso.of_isIso_fac_right
    ((canonicalRightDerivedCompositionMap F G).naturality (DerivedCategory.Q.map u)).symm

/-- The actual functorial factory supplies the augmentation used in the comparison. -/
theorem canonicalRightDerivedCompositionMap_isIso_cochain
    (hF : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      ((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective)
    (K : CochainComplex C ℤ) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) := by
  let κ := CochainComplex.functorialKInjectiveResolution C
  letI : (κ.functor.obj K).IsKInjective := κ.kInjective K
  letI : ((F.mapHomologicalComplex (.up ℤ)).obj (κ.functor.obj K)).IsKInjective :=
    hF (κ.functor.obj K) inferInstance
  letI : QuasiIso (κ.unit.app K) := κ.quasiIso K
  exact canonicalRightDerivedCompositionMap_isIso_of_model F G (κ.unit.app K)

/-- Structural preservation of K-injectives earns comparison on every actual derived input. -/
theorem canonicalRightDerivedCompositionMap_isIso
    (hF : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      ((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective)
    (A : DerivedCategory C) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app A) := by
  let K := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage A
  let χ := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objObjPreimageIso A
  letI := canonicalRightDerivedCompositionMap_isIso_cochain F G hF K
  exact IsIso.of_isIso_fac_left ((canonicalRightDerivedCompositionMap F G).naturality χ.hom)

/-- The ordinary-composite upper bound is transported through an earned native comparison. -/
theorem canonicalRightDerivedComposite_isLE
    (hKI : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      ((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective)
    (A : DerivedCategory C) (b : ℤ) [A.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj A).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI := canonicalRightDerivedCompositionMap_isIso F G hKI A
  letI := canonicalSequentialRightDerived_isLE F G A b dF dG hF hG
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (asIso ((canonicalRightDerivedCompositionMap F G).app A)).symm _

/-- Preservation of injective objects puts the actual bounded model in the intermediate KI class. -/
theorem image_nativeBoundedModel_isKInjective
    (hF : ∀ X : C, Injective X → Injective (F.obj X))
    (K : CochainComplex C ℤ) (b : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.nativeBoundedInjectiveModel K b)).
      IsKInjective := by
  let I := CochainComplex.nativeBoundedInjectiveModel K b
  letI : ∀ n : ℤ, Injective (((F.mapHomologicalComplex (.up ℤ)).obj I).X n) :=
    fun n => hF (I.X n) inferInstance
  exact CochainComplex.isKInjective_of_injective
    ((F.mapHomologicalComplex (.up ℤ)).obj I) b

/-- For a bounded-below original complex, injective preservation earns ordinary composition. -/
theorem canonicalRightDerivedCompositionMap_isIso_bounded
    (hF : ∀ X : C, Injective X → Injective (F.obj X))
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) := by
  letI := image_nativeBoundedModel_isKInjective F hF K b
  exact canonicalRightDerivedCompositionMap_isIso_of_model F G
    (CochainComplex.nativeBoundedInjectiveModelUnit K b)

/-- The same bounded computation earns the ordinary-composite amplitude from the two estimates. -/
theorem canonicalRightDerivedComposite_bounded_cochain_isLE
    (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (K : CochainComplex C ℤ) (a b : ℤ) [K.IsGE a] [K.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj (DerivedCategory.Q.obj K)).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI := canonicalRightDerivedCompositionMap_isIso_bounded F G hInj K a
  letI := canonicalSequentialRightDerived_isLE F G (DerivedCategory.Q.obj K) b dF dG hF hG
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (asIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K))).symm _

/-- The existing ordinary-single and bounded-to-total comparisons read the same composite model. -/
def canonicalRightDerivedCompositeSingleCohomologyIso (X : C) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅
      (DerivedCategory.homologyFunctor E (n : ℤ)).obj
        (RFG.obj ((DerivedCategory.singleFunctor C 0).obj X)) :=
  ((F ⋙ G).rightDerivedFunctorPlusSingleIso n).symm.app X ≪≫
    (F ⋙ G).rightDerivedFunctorPlusTotalCohomologyIso
      ((DerivedCategory.Plus.singleFunctor C 0).obj X) (n : ℤ) ≪≫
    (DerivedCategory.homologyFunctor E (n : ℤ)).mapIso
      (RFG.mapIso ((DerivedCategory.Plus.singleFunctorιIso C 0).app X))

/-- Injective preservation earns the ordinary composite's finite-CD estimate from the two factories. -/
theorem rightDerivedVanishingAbove_comp_of_preserves_injectives
    (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF)
    (hG : G.RightDerivedVanishingAbove dG) :
    (F ⋙ G).RightDerivedVanishingAbove (dF + dG) := by
  intro X n hn
  let K := (CochainComplex.singleFunctor C 0).obj X
  letI := canonicalRightDerivedComposite_bounded_cochain_isLE F G hInj K
    0 0 dF dG hF hG
  have hzero : IsZero ((DerivedCategory.homologyFunctor E (n : ℤ)).obj
      (RFG.obj ((DerivedCategory.singleFunctor C 0).obj X))) := by
    change IsZero ((DerivedCategory.homologyFunctor E (n : ℤ)).obj
      (RFG.obj (DerivedCategory.Q.obj K)))
    exact (RFG.obj (DerivedCategory.Q.obj K)).isZero_of_isLE
      (0 + ((dF + dG : ℕ) : ℤ)) (n : ℤ) (by exact_mod_cast hn)
  exact IsZero.of_iso hzero (canonicalRightDerivedCompositeSingleCohomologyIso F G X n)

/-- Once earned on actual injective models, the ordinary estimate feeds the existing full factory. -/
theorem canonicalRightDerivedComposite_isLE_of_preserves_injectives
    (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (A : DerivedCategory C) (b : ℤ) [A.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj A).IsLE (b + ((dF + dG : ℕ) : ℤ)) :=
  (F ⋙ G).canonicalTotalRightDerived_isLE A b (dF + dG)
    (rightDerivedVanishingAbove_comp_of_preserves_injectives F G hInj dF dG hF hG)

end CategoryTheory.Functor
