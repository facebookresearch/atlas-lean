/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedRightAcyclicCanonicalUnits

/-!
# Bounded derived composition from injective-to-acyclic images

Let F be additive and G additive and left exact. If every F-image of an
injective source object is G-acyclic in positive ordinary derived degrees,
the actual bounded injective model has a bounded G-acyclic F-image. The
existing acyclic-complex computation earns G's intermediate native unit.
The native derived-composition unit factorization therefore earns comparison
on the original bounded-below input.

The hypothesis is weaker than preservation of injective objects by F. No
invertible intermediate comparison or desired derived output is assumed.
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
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "FH" => F.mapHomotopyCategory (.up ℤ)
local notation "GH" => G.mapHomotopyCategory (.up ℤ)
local notation "FGH" => (F ⋙ G).mapHomotopyCategory (.up ℤ)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C (FH ⋙ LD)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D (GH ⋙ LE)
local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C (FGH ⋙ LE)
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C (FH ⋙ LD)
local notation "ηG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit D (GH ⋙ LE)
local notation "ηFG" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C (FGH ⋙ LE)
local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "PE" => (DerivedCategory.Plus.ι : DerivedCategory.Plus E ⥤ DerivedCategory E)

/-- F sends injectives to positive G-acyclic objects, with no unit comparison in the condition. -/
def InjectivesMapToRightAcyclic : Prop :=
  ∀ I : C, Injective I → PositiveRightDerivedAcyclic G (F.obj I)

/-- The old injective-preservation condition is a specialization of the acyclic-image condition. -/
theorem injectivesMapToRightAcyclic_of_preserves_injectives
    (hF : ∀ I : C, Injective I → Injective (F.obj I)) :
    InjectivesMapToRightAcyclic F G := by
  intro I hI
  letI : Injective (F.obj I) := hF I hI
  exact positiveRightDerivedAcyclic_of_injective G (F.obj I)

/-- The actual native bounded model supplies the required acyclic terms in its F-image. -/
theorem image_nativeBoundedModel_rightAcyclic_terms
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) (i : ℤ) :
    PositiveRightDerivedAcyclic G
      ((Fc.obj (CochainComplex.nativeBoundedInjectiveModel K b)).X i) :=
  hFG ((CochainComplex.nativeBoundedInjectiveModel K b).X i) inferInstance

variable [PreservesFiniteLimits G]

/-- Any actual bounded KI source model with a termwise G-acyclic F-image computes native composition. -/
theorem grothendieck_composition_isIso_at_acyclic_image_model
    (I : CochainComplex C ℤ) [I.IsKInjective] (b : ℤ) [I.IsStrictlyGE b]
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj I).X i)) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (LC.obj (qC.obj I))) := by
  letI := isIso_rightDerivedUnit_app_of_isKInjective (FH ⋙ LD) LC RF ηF I
  letI := isIso_rightDerivedUnit_app_of_isKInjective (FGH ⋙ LE) LC RFG ηFG I
  letI : IsIso (ηG.app (FH.obj (qC.obj I))) :=
    boundedRightAcyclic_homotopy_unit_isIso G (Fc.obj I) ⟨b, inferInstance⟩ hacy
  exact isIso_natTransOfIsRightDerivedFunctorComp_app
    (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)) LC LD LE
    (HomotopyCategory.quasiIso C (.up ℤ)) ηF ηG ηFG (qC.obj I)

/-- An actual source augmentation transports computation from that acyclic-image model. -/
theorem grothendieck_composition_isIso_of_acyclic_image_augmentation
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    (b : ℤ) [I.IsStrictlyGE b]
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G ((Fc.obj I).X i)) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) := by
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  let χ := (DerivedCategory.quotientCompQhIso C).app I
  letI := grothendieck_composition_isIso_at_acyclic_image_model F G I b hacy
  letI : IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj I)) :=
    IsIso.of_isIso_fac_left ((canonicalRightDerivedCompositionMap F G).naturality χ.hom)
  exact IsIso.of_isIso_fac_right
    ((canonicalRightDerivedCompositionMap F G).naturality (DerivedCategory.Q.map u)).symm

/-- The intermediate G-unit is earned on this bounded acyclic image, not supplied as a premise. -/
theorem grothendieck_image_bounded_model_unit_isIso
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) :
    IsIso (ηG.app (FH.obj (qC.obj (CochainComplex.nativeBoundedInjectiveModel K b)))) := by
  let I := CochainComplex.nativeBoundedInjectiveModel K b
  have hI : CochainComplex.plus D (Fc.obj I) := ⟨b, inferInstance⟩
  exact boundedRightAcyclic_homotopy_unit_isIso G (Fc.obj I) hI
    (image_nativeBoundedModel_rightAcyclic_terms F G hFG K b)

/-- All three actual units in native derived composition compute on the same native bounded model. -/
theorem grothendieck_composition_isIso_at_native_model
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app
      (LC.obj (qC.obj (CochainComplex.nativeBoundedInjectiveModel K b)))) := by
  exact grothendieck_composition_isIso_at_acyclic_image_model F G
    (CochainComplex.nativeBoundedInjectiveModel K b) b
    (image_nativeBoundedModel_rightAcyclic_terms F G hFG K b)

/-- The actual native augmentation transports this earned comparison to the original bounded input. -/
theorem grothendieck_composition_isIso_bounded_cochain
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) := by
  let I := CochainComplex.nativeBoundedInjectiveModel K b
  let u := CochainComplex.nativeBoundedInjectiveModelUnit K b
  letI : IsIso (DerivedCategory.Q.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso u).2 inferInstance
  let χ := (DerivedCategory.quotientCompQhIso C).app I
  letI := grothendieck_composition_isIso_at_native_model F G hFG K b
  letI : IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj I)) :=
    IsIso.of_isIso_fac_left ((canonicalRightDerivedCompositionMap F G).naturality χ.hom)
  exact IsIso.of_isIso_fac_right
    ((canonicalRightDerivedCompositionMap F G).naturality (DerivedCategory.Q.map u)).symm

/-- A genuinely bounded-below derived object supplies its own native bounded representative. -/
theorem grothendieck_composition_isIso_onPlus
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory.Plus C) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app A.obj) := by
  obtain ⟨b, hb⟩ := A.property
  letI : A.obj.IsGE b := hb
  obtain ⟨K, hK, ⟨χ⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE A.obj b
  letI : K.IsStrictlyGE b := hK
  letI := grothendieck_composition_isIso_bounded_cochain F G hFG K b
  exact IsIso.of_isIso_fac_right ((canonicalRightDerivedCompositionMap F G).naturality χ.hom).symm

/-- The actual native composition map, restricted to bounded-below inputs, is now an isomorphism. -/
def grothendieckCompositionRestrictedTotalIso
    (hFG : InjectivesMapToRightAcyclic F G) :
    PC ⋙ RFG ≅ PC ⋙ canonicalSequentialRightDerivedFunctor F G := by
  letI : ∀ A : DerivedCategory.Plus C,
      IsIso ((whiskerLeft PC (canonicalRightDerivedCompositionMap F G)).app A) :=
    fun A => grothendieck_composition_isIso_onPlus F G hFG A
  exact asIso (whiskerLeft PC (canonicalRightDerivedCompositionMap F G))

/-- The existing ordinary bounded-to-total comparison gives Grothendieck composition in the full target. -/
def grothendieckCompositionBoundedIntoFullIso
    (hFG : InjectivesMapToRightAcyclic F G) :
    (F ⋙ G).rightDerivedFunctorPlus ⋙ PE ≅ PC ⋙ canonicalSequentialRightDerivedFunctor F G :=
  (F ⋙ G).rightDerivedFunctorPlusTotalIso ≪≫ grothendieckCompositionRestrictedTotalIso F G hFG

/-- Both actual native bounded functors compute the same Grothendieck composition. -/
def grothendieckCompositionBoundedFunctorsIntoFullIso
    (hFG : InjectivesMapToRightAcyclic F G) :
    (F ⋙ G).rightDerivedFunctorPlus ⋙ PE ≅ canonicalSequentialRightDerivedPlusIntoFull F G :=
  grothendieckCompositionBoundedIntoFullIso F G hFG ≪≫
    (canonicalSequentialRightDerivedPlusTotalIso F G).symm

/-- Full faithfulness of target inclusion lifts this earned comparison to the native bounded target. -/
def grothendieckCompositionPlusIso
    (hFG : InjectivesMapToRightAcyclic F G) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  ((whiskeringRight (DerivedCategory.Plus C) (DerivedCategory.Plus E) (DerivedCategory E)).obj PE).
    preimageIso (grothendieckCompositionBoundedFunctorsIntoFullIso F G hFG ≪≫
      (associator F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus PE).symm)

/-- The original bounded morphism commutes with this actual native comparison. -/
@[reassoc]
theorem grothendieckCompositionBoundedIntoFullIso_naturality
    (hFG : InjectivesMapToRightAcyclic F G) {A B : DerivedCategory.Plus C} (f : A ⟶ B) :
    PE.map ((F ⋙ G).rightDerivedFunctorPlus.map f) ≫
        (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app B =
      (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app A ≫
        (canonicalSequentialRightDerivedFunctor F G).map (PC.map f) :=
  (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.naturality f

/-- The earned comparison retains the actual native unit factorization through both stages. -/
@[reassoc]
theorem grothendieckCompositionBoundedIntoFullIso_unit
    (hFG : InjectivesMapToRightAcyclic F G) (K : HomotopyCategory.Plus C) :
    PE.map ((F ⋙ G).rightDerivedFunctorPlusUnith.app K) ≫
        (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app
          (DerivedCategory.Plus.Qh.obj K) =
      LE.map ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K.obj) ≫
        ηG.app (FH.obj K.obj) ≫ RG.map (ηF.app K.obj) := by
  change PE.map ((F ⋙ G).rightDerivedFunctorPlusUnith.app K) ≫
      (F ⋙ G).rightDerivedFunctorPlusTotalIso.hom.app (DerivedCategory.Plus.Qh.obj K) ≫
      (canonicalRightDerivedCompositionMap F G).app (LC.obj K.obj) = _
  rw [← Category.assoc, (F ⋙ G).rightDerivedFunctorPlusTotalIso_unit_app,
    canonicalRightDerivedCompositionMap_unit]

end CategoryTheory.Functor
