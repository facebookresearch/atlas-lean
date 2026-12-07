/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckBoundedDerivedComposition

/-!
# Actual augmentation and model maps under Grothendieck acyclic-image composition

An actual bounded K-injective source model whose F-image has G-acyclic terms
computes sequential derivation through the native composition comparison.
The source augmentation, mapped coefficient augmentation and native model
maps retain their original equations. Naturality accepts augmentation
homotopies, so it applies to the actual native bounded-model maps.

The intermediate F-image is not required to be injective or K-injective.
Its G-unit is earned from bounded acyclic-complex computation.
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
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "FGc" => (F ⋙ G).mapHomologicalComplex (.up ℤ)
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ LD
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh
local notation "H" => DerivedCategory.homologyFunctor E

/-- The existing KI model comparison retains the canonical unit after localization of its augmentation. -/
@[reassoc]
theorem canonicalDerivedKInjectiveCoefficientModelIso_localized_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] :
    (canonicalDerivedKInjectiveCoefficientModelIso F u).hom ≫
        RF.map (DerivedCategory.Q.map u) = F.canonicalTotalRightDerivedComplexUnit I := by
  have hc := (DerivedCategory.quotientCompQhIso C).hom.naturality u
  dsimp only [canonicalDerivedKInjectiveCoefficientModelIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, canonicalTotalRightDerivedComplexUnit]
  simp only [Category.assoc]
  rw [← RF.map_comp, ← hc, RF.map_comp,
    rightDerivedKInjectiveModelIso_localized_unit_assoc]
  simp only [Category.assoc]

variable [PreservesFiniteLimits G]

/-- The model is computed from the actual source augmentation and earned acyclic-image composition. -/
def grothendieckAcyclicImageModelIso
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    (b : ℤ) [I.IsStrictlyGE b]
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj I).X i)) :
    DerivedCategory.Q.obj (FGc.obj I) ≅
      (canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K) := by
  letI := grothendieck_composition_isIso_of_acyclic_image_augmentation F G u b hacy
  exact canonicalDerivedKInjectiveCoefficientModelIso (F ⋙ G) u ≪≫
    asIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K))

/-- The actual mapped source augmentation is the original two-stage canonical cochain unit. -/
@[reassoc]
theorem grothendieckAcyclicImageModelIso_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    (b : ℤ) [I.IsStrictlyGE b]
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj I).X i)) :
    DerivedCategory.Q.map (FGc.map u) ≫ (grothendieckAcyclicImageModelIso F G u b hacy).hom =
      canonicalCompositeComplexUnit F G K := by
  dsimp only [grothendieckAcyclicImageModelIso, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, canonicalDerivedKInjectiveCoefficientModelIso_unit,
    canonicalRightDerivedCompositionMap_cochain_unit]

/-- Localization of the same augmentation retains the actual sequential unit on its model. -/
@[reassoc]
theorem grothendieckAcyclicImageModelIso_localized_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    (b : ℤ) [I.IsStrictlyGE b]
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj I).X i)) :
    (grothendieckAcyclicImageModelIso F G u b hacy).hom ≫
        (canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map u) =
      canonicalCompositeComplexUnit F G I := by
  dsimp only [grothendieckAcyclicImageModelIso, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, ← (canonicalRightDerivedCompositionMap F G).naturality,
    ← Category.assoc, canonicalDerivedKInjectiveCoefficientModelIso_localized_unit,
    canonicalRightDerivedCompositionMap_cochain_unit]

/-- Augmentation homotopies give exact naturality of the computed source/model maps. -/
@[reassoc]
theorem grothendieckAcyclicImageModelIso_naturality_of_homotopy
    {K L I J : CochainComplex C ℤ} (f : K ⟶ L) (t : I ⟶ J)
    (u : K ⟶ I) (v : L ⟶ J) [QuasiIso u] [QuasiIso v] [I.IsKInjective] [J.IsKInjective]
    (b c : ℤ) [I.IsStrictlyGE b] [J.IsStrictlyGE c]
    (hI : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj I).X i))
    (hJ : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj J).X i))
    (h : Homotopy (u ≫ t) (f ≫ v)) :
    DerivedCategory.Q.map (FGc.map t) ≫ (grothendieckAcyclicImageModelIso F G v c hJ).hom =
      (grothendieckAcyclicImageModelIso F G u b hI).hom ≫
        (canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f) := by
  letI : IsIso (DerivedCategory.Q.map v) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso v).2 inferInstance
  apply (cancel_mono ((canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map v))).1
  rw [Category.assoc, grothendieckAcyclicImageModelIso_localized_unit,
    canonicalCompositeComplexUnit_naturality, Category.assoc, ← Functor.map_comp,
    ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q_map_eq_of_homotopy h,
    DerivedCategory.Q.map_comp, Functor.map_comp, ← Category.assoc,
    grothendieckAcyclicImageModelIso_localized_unit]

/-- The actual native bounded source model computes composition under the weaker acyclic-image hypothesis. -/
def grothendieckNativeBoundedModelIso
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    DerivedCategory.Q.obj (FGc.obj (CochainComplex.nativeBoundedInjectiveModel K b)) ≅
      (canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K) :=
  grothendieckAcyclicImageModelIso F G (CochainComplex.nativeBoundedInjectiveModelUnit K b) b
    (image_nativeBoundedModel_rightAcyclic_terms F G hFG K b)

/-- The actual native augmentation gives the original unit, without a mapped-QI premise. -/
@[reassoc]
theorem grothendieckNativeBoundedModelIso_unit
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    DerivedCategory.Q.map (FGc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b)) ≫
        (grothendieckNativeBoundedModelIso F G hFG K b).hom =
      canonicalCompositeComplexUnit F G K :=
  grothendieckAcyclicImageModelIso_unit F G (CochainComplex.nativeBoundedInjectiveModelUnit K b) b
    (image_nativeBoundedModel_rightAcyclic_terms F G hFG K b)

/-- The actual native model map and its earned augmentation homotopy give original-map naturality. -/
@[reassoc]
theorem grothendieckNativeBoundedModelIso_naturality
    (hFG : InjectivesMapToRightAcyclic F G) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (b c : ℤ) [K.IsGE b] [L.IsGE c] :
    DerivedCategory.Q.map (FGc.map (CochainComplex.nativeBoundedInjectiveModelMap f b c)) ≫
        (grothendieckNativeBoundedModelIso F G hFG L c).hom =
      (grothendieckNativeBoundedModelIso F G hFG K b).hom ≫
        (canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f) :=
  grothendieckAcyclicImageModelIso_naturality_of_homotopy F G f
    (CochainComplex.nativeBoundedInjectiveModelMap f b c)
    (CochainComplex.nativeBoundedInjectiveModelUnit K b)
    (CochainComplex.nativeBoundedInjectiveModelUnit L c) b c
    (image_nativeBoundedModel_rightAcyclic_terms F G hFG K b)
    (image_nativeBoundedModel_rightAcyclic_terms F G hFG L c)
    (CochainComplex.nativeBoundedInjectiveModelMap_unitHomotopy f b c)

/-- The old injective-image model is retained as the same actual comparison specialization. -/
theorem grothendieckNativeBoundedModelIso_eq_injective_specialization
    (hInj : ∀ I : C, Injective I → Injective (F.obj I))
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    grothendieckNativeBoundedModelIso F G
        (injectivesMapToRightAcyclic_of_preserves_injectives F G hInj) K b =
      canonicalCompositeNativeBoundedModelIso F G hInj K b := rfl

/-- Native homology reads the same computed noninjective acyclic-image coefficient model. -/
def grothendieckNativeBoundedModelCohomologyIso
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (FGc.obj (CochainComplex.nativeBoundedInjectiveModel K b)).homology n ≅
      (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors E n).symm.app _ ≪≫
    (H n).mapIso (grothendieckNativeBoundedModelIso F G hFG K b)

/-- Actual native model cohomology maps give the original sequential derived maps. -/
@[reassoc]
theorem grothendieckNativeBoundedModelCohomologyIso_naturality
    (hFG : InjectivesMapToRightAcyclic F G) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    HomologicalComplex.homologyMap
        (FGc.map (CochainComplex.nativeBoundedInjectiveModelMap f b c)) n ≫
        (grothendieckNativeBoundedModelCohomologyIso F G hFG L c n).hom =
      (grothendieckNativeBoundedModelCohomologyIso F G hFG K b n).hom ≫
        (H n).map ((canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f)) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (FGc.map (CochainComplex.nativeBoundedInjectiveModelMap f b c))
  dsimp only [grothendieckNativeBoundedModelCohomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    grothendieckNativeBoundedModelIso_naturality, (H n).map_comp]
  simp only [Category.assoc]

end CategoryTheory.Functor
