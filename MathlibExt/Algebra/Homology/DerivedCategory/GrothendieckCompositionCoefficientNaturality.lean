/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckAcyclicCohomologyUnits

/-!
# Coefficient naturality of the actual derived-composition comparison

The native ordinary-to-sequential comparison is natural in both additive
coefficient functors. This is earned from the actual cochain unit equations
on K-injective computing objects, then transported through actual source
factory augmentations and localization charts. No comparison isomorphism is
assumed in this naturality statement.

The bounded Grothendieck isomorphisms and acyclic-image model computations
therefore preserve these same coefficient maps when each set of acyclicity
hypotheses earns its own comparison.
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
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  {G G' : D ⥤ E} [G.Additive] [G'.Additive] (τ : F ⟶ F') (σ : G ⟶ G')

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LE" => (DerivedCategory.Qh : HomotopyCategory E (.up ℤ) ⥤ DerivedCategory E)
local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ LE)
local notation "ηFG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C
  ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ LE)
local notation "a" => (canonicalCompositeCoefficientMap τ σ).canonicalTotalRightDerivedCoefficientMap
local notation "b" => canonicalSequentialRightDerivedCoefficientMap τ σ

/-- The actual canonical ordinary-composite unit is invertible on a source KI computing object. -/
private theorem ordinaryCompositeUnit_isIso_at_KI (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((F ⋙ G).canonicalTotalRightDerivedComplexUnit I) := by
  letI := isIso_rightDerivedUnit_app_of_isKInjective
    ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ LE) LC RFG ηFG I
  dsimp only [canonicalTotalRightDerivedComplexUnit]
  infer_instance

/-- Actual unit factorization earns coefficient naturality on each source KI computing object. -/
theorem canonicalCompositionMap_coefficient_naturality_at_KI
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    a.app (DerivedCategory.Q.obj I) ≫
        (canonicalRightDerivedCompositionMap F' G').app (DerivedCategory.Q.obj I) =
      (canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj I) ≫
        b.app (DerivedCategory.Q.obj I) := by
  letI := ordinaryCompositeUnit_isIso_at_KI (F := F) (G := G) I
  apply (cancel_epi ((F ⋙ G).canonicalTotalRightDerivedComplexUnit I)).1
  simp only [Category.assoc]
  rw [← (canonicalCompositeCoefficientMap τ σ).
      canonicalTotalRightDerivedComplexUnit_coefficient_naturality_assoc,
    canonicalRightDerivedCompositionMap_cochain_unit,
    canonicalCompositeComplexUnit_coefficient_naturality,
    ← canonicalRightDerivedCompositionMap_cochain_unit_assoc]

/-- The actual source factory augmentation transports the same coefficient equation to the original cochain input. -/
theorem canonicalCompositionMap_coefficient_naturality_cochain (K : CochainComplex C ℤ) :
    a.app (DerivedCategory.Q.obj K) ≫
        (canonicalRightDerivedCompositionMap F' G').app (DerivedCategory.Q.obj K) =
      (canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K) ≫
        b.app (DerivedCategory.Q.obj K) := by
  let κ := CochainComplex.functorialKInjectiveResolution C
  let u := κ.unit.app K
  let γ₁ := a ≫ canonicalRightDerivedCompositionMap F' G'
  let γ₂ := canonicalRightDerivedCompositionMap F G ≫ b
  letI : QuasiIso u := κ.quasiIso K
  letI : (κ.functor.obj K).IsKInjective := κ.kInjective K
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  change γ₁.app (DerivedCategory.Q.obj K) = γ₂.app (DerivedCategory.Q.obj K)
  apply (cancel_mono ((canonicalSequentialRightDerivedFunctor F' G').map (DerivedCategory.Q.map u))).1
  rw [← γ₁.naturality, ← γ₂.naturality]
  exact congrArg (fun f => RFG.map (DerivedCategory.Q.map u) ≫ f)
    (canonicalCompositionMap_coefficient_naturality_at_KI τ σ (κ.functor.obj K))

/-- Both actual additive coefficient transformations preserve the native composition comparison. -/
@[reassoc]
theorem canonicalRightDerivedCompositionMap_coefficient_naturality :
    a ≫ canonicalRightDerivedCompositionMap F' G' =
      canonicalRightDerivedCompositionMap F G ≫ b := by
  ext A
  let K := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage A
  let χ := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objObjPreimageIso A
  let γ₁ := a ≫ canonicalRightDerivedCompositionMap F' G'
  let γ₂ := canonicalRightDerivedCompositionMap F G ≫ b
  change γ₁.app A = γ₂.app A
  apply (cancel_epi (RFG.map χ.hom)).1
  rw [γ₁.naturality, γ₂.naturality]
  exact congrArg (fun f => f ≫ (canonicalSequentialRightDerivedFunctor F' G').map χ.hom)
    (canonicalCompositionMap_coefficient_naturality_cochain τ σ K)

@[reassoc]
theorem canonicalRightDerivedCompositionMap_coefficient_naturality_app (A : DerivedCategory C) :
    a.app A ≫ (canonicalRightDerivedCompositionMap F' G').app A =
      (canonicalRightDerivedCompositionMap F G).app A ≫ b.app A :=
  congr_app (canonicalRightDerivedCompositionMap_coefficient_naturality τ σ) A

/-- Actual coefficient transformations preserve the existing source KI augmentation computation. -/
@[reassoc]
theorem canonicalDerivedKInjectiveModelIso_coefficient_naturality
    {J J' : C ⥤ E} [J.Additive] [J'.Additive] (ρ : J ⟶ J')
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] :
    DerivedCategory.Q.map ((ρ.mapHomologicalComplex (.up ℤ)).app I) ≫
        (canonicalDerivedKInjectiveCoefficientModelIso J' u).hom =
      (canonicalDerivedKInjectiveCoefficientModelIso J u).hom ≫
        ρ.canonicalTotalRightDerivedCoefficientMap.app (DerivedCategory.Q.obj K) := by
  let RJ' := HomotopyCategory.KInjectiveResolution.totalRightDerived C
    (J'.mapHomotopyCategory (.up ℤ) ⋙ LE)
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  apply (cancel_mono (RJ'.map (DerivedCategory.Q.map u))).1
  rw [Category.assoc, canonicalDerivedKInjectiveCoefficientModelIso_localized_unit,
    Category.assoc, ← ρ.canonicalTotalRightDerivedCoefficientMap.naturality,
    ← Category.assoc, canonicalDerivedKInjectiveCoefficientModelIso_localized_unit]
  exact ρ.canonicalTotalRightDerivedComplexUnit_coefficient_naturality I

variable [PreservesFiniteLimits G] [PreservesFiniteLimits G']

/-- Independently earned bounded Grothendieck comparisons preserve both coefficient transformations. -/
@[reassoc]
theorem grothendieckCompositionBoundedIntoFullIso_coefficient_naturality
    (hFG : InjectivesMapToRightAcyclic F G) (hF'G' : InjectivesMapToRightAcyclic F' G')
    (A : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := E)).map
        ((canonicalCompositeCoefficientMap τ σ).rightDerivedFunctorPlus.app A) ≫
        (grothendieckCompositionBoundedIntoFullIso F' G' hF'G').hom.app A =
      (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app A ≫ b.app A.obj := by
  change (DerivedCategory.Plus.ι (C := E)).map
      ((canonicalCompositeCoefficientMap τ σ).rightDerivedFunctorPlus.app A) ≫
      (F' ⋙ G').rightDerivedFunctorPlusTotalIso.hom.app A ≫
      (canonicalRightDerivedCompositionMap F' G').app A.obj =
    (F ⋙ G).rightDerivedFunctorPlusTotalIso.hom.app A ≫
      (canonicalRightDerivedCompositionMap F G).app A.obj ≫ b.app A.obj
  rw [(canonicalCompositeCoefficientMap τ σ).
      canonicalBoundedTotalComparison_coefficient_naturality_app_assoc,
    canonicalRightDerivedCompositionMap_coefficient_naturality_app]

/-- Each acyclic-image model earns its comparison independently, then both actual coefficient maps preserve it. -/
@[reassoc]
theorem grothendieckAcyclicImageModelIso_coefficient_naturality
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    (c : ℤ) [I.IsStrictlyGE c]
    (hI : ∀ i : ℤ, PositiveRightDerivedAcyclic G
      (((F.mapHomologicalComplex (.up ℤ)).obj I).X i))
    (hI' : ∀ i : ℤ, PositiveRightDerivedAcyclic G'
      (((F'.mapHomologicalComplex (.up ℤ)).obj I).X i)) :
    DerivedCategory.Q.map
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app I) ≫
        (grothendieckAcyclicImageModelIso F' G' u c hI').hom =
      (grothendieckAcyclicImageModelIso F G u c hI).hom ≫ b.app (DerivedCategory.Q.obj K) := by
  dsimp only [grothendieckAcyclicImageModelIso, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, canonicalDerivedKInjectiveModelIso_coefficient_naturality,
    Category.assoc, canonicalRightDerivedCompositionMap_coefficient_naturality_app]
  simp only [Category.assoc]

end CategoryTheory.Functor
