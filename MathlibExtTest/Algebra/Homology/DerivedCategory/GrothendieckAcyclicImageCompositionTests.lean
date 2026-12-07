/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckCompositionCoefficientNaturality

/-!
# Actual acyclic-image composition and model-map clients

The clients retain positive ordinary derived vanishing, left-exactness of the
second coefficient functor, native model augmentations and their homotopies.
No intermediate model comparison is supplied as a premise. The concrete
modulus-two coefficient is acyclic for identity while genuinely noninjective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE wB

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor

namespace MathlibExtTest.GrothendieckAcyclicImageComposition

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  {G G' : D ⥤ E} [G.Additive] [G'.Additive]

local notation "FGc" => (F ⋙ G).mapHomologicalComplex (.up ℤ)
local notation "H" => DerivedCategory.homologyFunctor E
local notation "tC" => DerivedCategory.TStructure.t (C := C)
local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

-- The old injective condition supplies the weaker ordinary positive-derived vanishing condition.
example (hInj : ∀ I : C, Injective I → Injective (F.obj I)) :
    InjectivesMapToRightAcyclic F G :=
  injectivesMapToRightAcyclic_of_preserves_injectives F G hInj

variable [PreservesFiniteLimits G]

-- The actual singleton unit is earned from ordinary G-acyclicity, including degree zero.
example (X : D) (hX : PositiveRightDerivedAcyclic G X) :
    IsIso (G.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor D 0).obj X)) :=
  boundedRightAcyclic_single_unit_isIso G X hX

-- The actual bounded acyclic complex computes the total canonical cochain unit.
example (J : CochainComplex D ℤ) (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) :
    IsIso (G.canonicalTotalRightDerivedComplexUnit J) :=
  boundedRightAcyclic_cochain_unit_isIso G J hJ hacy

-- The mapped acyclic-model augmentation is the original unit, without a mapped-QI premise.
example {K J : CochainComplex D ℤ} (u : K ⟶ J) [QuasiIso u]
    (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) :
    DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map u) ≫
        (boundedRightAcyclicAugmentationModelIso G u hJ hacy).hom =
      G.canonicalTotalRightDerivedComplexUnit K :=
  boundedRightAcyclicAugmentationModelIso_unit G u hJ hacy

-- The native source model computes composition from its actual acyclic F-image.
example (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b : ℤ) :
    IsIso ((canonicalRightDerivedCompositionMap F G).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj
        (CochainComplex.nativeBoundedInjectiveModel K b)))) :=
  grothendieck_composition_isIso_at_native_model F G hFG K b

-- The actual native augmentation earns comparison on the original cohomologically bounded input.
example (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ)
    (b : ℤ) [K.IsGE b] :
    IsIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K)) :=
  grothendieck_composition_isIso_bounded_cochain F G hFG K b

-- A bounded derived morphism is read by the actual Grothendieck comparison.
example (hFG : InjectivesMapToRightAcyclic F G) {A B : DerivedCategory.Plus C} (f : A ⟶ B) :
    (DerivedCategory.Plus.ι (C := E)).map ((F ⋙ G).rightDerivedFunctorPlus.map f) ≫
        (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app B =
      (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app A ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((DerivedCategory.Plus.ι (C := C)).map f) :=
  grothendieckCompositionBoundedIntoFullIso_naturality F G hFG f

-- The actual native augmentation preserves both original cochain units after F and G.
example (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ)
    (b : ℤ) [K.IsGE b] :
    DerivedCategory.Q.map (FGc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b)) ≫
        (grothendieckNativeBoundedModelIso F G hFG K b).hom =
      canonicalCompositeComplexUnit F G K :=
  grothendieckNativeBoundedModelIso_unit F G hFG K b

-- The actual native model morphism is covered through its earned augmentation homotopy.
example (hFG : InjectivesMapToRightAcyclic F G) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (b c : ℤ) [K.IsGE b] [L.IsGE c] :
    DerivedCategory.Q.map (FGc.map (CochainComplex.nativeBoundedInjectiveModelMap f b c)) ≫
        (grothendieckNativeBoundedModelIso F G hFG L c).hom =
      (grothendieckNativeBoundedModelIso F G hFG K b).hom ≫
        (canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f) :=
  grothendieckNativeBoundedModelIso_naturality F G hFG f b c

-- The same actual model map reads the degree-one original cohomology map.
example (hFG : InjectivesMapToRightAcyclic F G) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (b c : ℤ) [K.IsGE b] [L.IsGE c] :
    HomologicalComplex.homologyMap
        (FGc.map (CochainComplex.nativeBoundedInjectiveModelMap f b c)) 1 ≫
        (grothendieckNativeBoundedModelCohomologyIso F G hFG L c 1).hom =
      (grothendieckNativeBoundedModelCohomologyIso F G hFG K b 1).hom ≫
        (H 1).map ((canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f)) :=
  grothendieckNativeBoundedModelCohomologyIso_naturality F G hFG f b c 1

-- The old injective-image owner is exactly the same actual model specialization.
example (hInj : ∀ I : C, Injective I → Injective (F.obj I))
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    grothendieckNativeBoundedModelIso F G
        (injectivesMapToRightAcyclic_of_preserves_injectives F G hInj) K b =
      canonicalCompositeNativeBoundedModelIso F G hInj K b :=
  grothendieckNativeBoundedModelIso_eq_injective_specialization F G hInj K b

-- Ordinary composite finite-CD is earned from the two estimates and actual acyclic-image computation.
example (hFG : InjectivesMapToRightAcyclic F G)
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    (F ⋙ G).RightDerivedVanishingAbove 3 :=
  rightDerivedVanishingAbove_comp_of_injective_acyclic_images F G hFG 1 2 hF hG

-- The actual full derived upper bound follows from the earned ordinary estimate.
example (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (b : ℤ) [A.IsLE b]
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    (RFG.obj A).IsLE (b + 3) :=
  grothendieckComposite_isLE F G hFG A b 1 2 hF hG

-- At total dimension three the literal shift-first ordinary-composite tail has H3/H4 zero.
example (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    IsZero ((H 3).obj (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) ∧
      IsZero ((H 4).obj (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  grothendieckComposite_shiftTwoTruncNegOne_dimensionThree F G hFG A 1 2 (by decide) hF hG

-- Total dimension four earns degree-four tail vanishing, without degree-three tail vanishing.
example (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 2) (hG : G.RightDerivedVanishingAbove 2) :
    IsZero ((H 4).obj (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  grothendieckComposite_shiftTwoTruncNegOne_dimensionFour F G hFG A 2 2 (by decide) hF hG

-- The actual degree-three projection is epimorphic at that total dimension-four bound.
example (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 2) (hG : G.RightDerivedVanishingAbove 2) :
    Epi ((H 3).map (RFG.shiftedTruncationProjection A 2 (-1))) :=
  grothendieckComposite_shiftedTail_projection_epi F G hFG A 2 (-1) 2 2 hF hG 3 (by decide)

-- Acyclicity hypotheses for the two coefficient pairs are earned independently.
example [PreservesFiniteLimits G'] (τ : F ⟶ F') (σ : G ⟶ G')
    (hFG : InjectivesMapToRightAcyclic F G) (hF'G' : InjectivesMapToRightAcyclic F' G')
    (A : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := E)).map
        ((canonicalCompositeCoefficientMap τ σ).rightDerivedFunctorPlus.app A) ≫
        (grothendieckCompositionBoundedIntoFullIso F' G' hF'G').hom.app A =
      (grothendieckCompositionBoundedIntoFullIso F G hFG).hom.app A ≫
        (canonicalSequentialRightDerivedCoefficientMap τ σ).app A.obj :=
  grothendieckCompositionBoundedIntoFullIso_coefficient_naturality τ σ hFG hF'G' A

-- Even the native comparison maps are coefficient-natural before any acyclicity is supplied.
example (τ : F ⟶ F') (σ : G ⟶ G') (A : DerivedCategory C) :
    (canonicalCompositeCoefficientMap τ σ).canonicalTotalRightDerivedCoefficientMap.app A ≫
        (canonicalRightDerivedCompositionMap F' G').app A =
      (canonicalRightDerivedCompositionMap F G).app A ≫
        (canonicalSequentialRightDerivedCoefficientMap τ σ).app A :=
  canonicalRightDerivedCompositionMap_coefficient_naturality_app τ σ A

end MathlibExtTest.GrothendieckAcyclicImageComposition

namespace MathlibExtTest.RightAcyclicNoninjectiveCoefficient

variable [HasDerivedCategory.{wB} AddCommGrpCat.{0}]

-- This actual coefficient is positive-right-acyclic for identity and nevertheless noninjective.
example : PositiveRightDerivedAcyclic (𝟭 AddCommGrpCat.{0}) RightAcyclicModTwo.M ∧
    ¬ Injective RightAcyclicModTwo.M :=
  RightAcyclicModTwo.actual_acyclic_noninjective_coefficient

-- Its actual noninjective singleton is computed by the existing native bounded acyclic unit.
example : IsIso ((𝟭 AddCommGrpCat.{0}).canonicalTotalRightDerivedComplexUnit
    ((CochainComplex.singleFunctor AddCommGrpCat.{0} 0).obj RightAcyclicModTwo.M)) :=
  RightAcyclicModTwo.actual_noninjective_singleton_unit_isIso

end MathlibExtTest.RightAcyclicNoninjectiveCoefficient
