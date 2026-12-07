/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ComposedShiftedUpperCutUnitMaps

/-!
# Actual map and boundary clients for composed finite-CD bounds

These clients keep separate finite-CD estimates and explicit injective/model
preservation hypotheses. They read actual coefficient transformations,
factory augmentations and native bounded-to-total connecting maps. The
modulus-two clients are native upper-amplitude boundary objects and make no
geometric Γ nonvanishing claim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE wB

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor

namespace MathlibExtTest.CanonicalCompositeFiniteCD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  {G G' : D ⥤ E} [G.Additive] [G'.Additive]

local notation "H" => DerivedCategory.homologyFunctor E
local notation "tC" => DerivedCategory.TStructure.t (C := C)
local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

-- Sequential estimation earns its intermediate and final bounds without injective preservation.
example (A : DerivedCategory C) (b : ℤ) [A.IsLE b]
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    ((canonicalSequentialRightDerivedFunctor F G).obj A).IsLE (b + 3) :=
  canonicalSequentialRightDerived_isLE F G A b 1 2 hF hG

-- The ordinary coefficient composite has a finite-CD estimate under actual injective preservation.
example (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    (F ⋙ G).RightDerivedVanishingAbove 3 :=
  rightDerivedVanishingAbove_comp_of_preserves_injectives F G hInj 1 2 hF hG

-- Native truncation earns the input bound before the ordinary-composite factory is used.
example (hInj : ∀ X : C, Injective X → Injective (F.obj X)) (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧))).IsLE 2 :=
  canonicalRightDerivedComposite_isLE_of_preserves_injectives F G hInj
    ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)) (-1) 1 2 hF hG

-- The actual degree-three and degree-four projections are isos under a sum at most three.
example (A : DerivedCategory C) (dF dG : ℕ) (hd : dF + dG ≤ 3)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    IsIso ((H 3).map ((canonicalSequentialRightDerivedFunctor F G).
        shiftedTruncationProjection A 2 (-1))) ∧
      IsIso ((H 4).map ((canonicalSequentialRightDerivedFunctor F G).
        shiftedTruncationProjection A 2 (-1))) :=
  canonicalSequentialShiftTwoTruncNegOne_dimensionThree F G A dF dG hd hF hG

-- At total allowance four the degree-four comparison and degree-three epimorphism remain distinct.
example (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 2) (hG : G.RightDerivedVanishingAbove 2) :
    IsIso ((H 4).map ((canonicalSequentialRightDerivedFunctor F G).
        shiftedTruncationProjection A 2 (-1))) ∧
      Epi ((H 3).map ((canonicalSequentialRightDerivedFunctor F G).
        shiftedTruncationProjection A 2 (-1))) :=
  canonicalSequentialShiftTwoTruncNegOne_dimensionFour F G A 2 2 (by decide) hF hG

-- The same literal shifted upper tail has zero degree three at allowance three.
example (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2) :
    IsZero ((H 3).obj ((canonicalSequentialRightDerivedFunctor F G).obj
      ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  canonicalSequentialShiftedTail_isZero_above F G A 2 (-1) 1 2 hF hG 3 (by decide)

-- At allowance four the earned strict-upper zero group is degree four.
example (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 2) (hG : G.RightDerivedVanishingAbove 2) :
    IsZero ((H 4).obj ((canonicalSequentialRightDerivedFunctor F G).obj
      ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  canonicalSequentialShiftedTail_isZero_above F G A 2 (-1) 2 2 hF hG 4 (by decide)

-- The ordinary-composite unit is read by the actual native comparison, not a supplied iso.
example (K : CochainComplex C ℤ) :
    (F ⋙ G).canonicalTotalRightDerivedComplexUnit K ≫
        (canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K) =
      canonicalCompositeComplexUnit F G K :=
  canonicalRightDerivedCompositionMap_cochain_unit F G K

-- Both actual coefficient transformations preserve the literal original cochain units.
example (τ : F ⟶ F') (σ : G ⟶ G') (A : CochainComplex C ℤ) :
    DerivedCategory.Q.map
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app
          ((A⟦(2 : ℤ)⟧).truncLE (-1))) ≫
        canonicalCompositeShiftedTailComplexUnit F' G' A 2 (-1) =
      canonicalCompositeShiftedTailComplexUnit F G A 2 (-1) ≫
        (canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((tC.truncLE (-1)).obj ((DerivedCategory.Q.obj A)⟦(2 : ℤ)⟧)) :=
  canonicalCompositeShiftedTailComplexUnit_coefficient_naturality τ σ A 2 (-1)

-- An original cochain morphism is read by the same actual shifted-tail unit.
example {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    DerivedCategory.Q.map (((F ⋙ G).mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.shiftedUpperTruncationFunctor C 2 (-1)).map f)) ≫
        canonicalCompositeShiftedTailComplexUnit F G B 2 (-1) =
      canonicalCompositeShiftedTailComplexUnit F G A 2 (-1) ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor 2 (-1)).map (DerivedCategory.Q.map f)) :=
  canonicalCompositeShiftedTailComplexUnit_naturality F G f 2 (-1)

-- The actual factory model map computes the original derived-tail morphism.
example (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ,
      ((F.mapHomologicalComplex (.up ℤ)).obj (κ.functor.obj K)).IsKInjective)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    HomologicalComplex.homologyMap (((F ⋙ G).mapHomologicalComplex (.up ℤ)).map
        (κ.functor.map ((CochainComplex.shiftedUpperTruncationFunctor C 2 (-1)).map f))) 3 ≫
        (canonicalCompositeShiftedTailFactoryCohomologyIso F G κ hFκ B 2 (-1) 3).hom =
      (canonicalCompositeShiftedTailFactoryCohomologyIso F G κ hFκ A 2 (-1) 3).hom ≫
        (H 3).map ((canonicalSequentialRightDerivedFunctor F G).map
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor 2 (-1)).map (DerivedCategory.Q.map f))) :=
  canonicalCompositeShiftedTailFactoryCohomologyIso_naturality F G κ hFκ f 2 (-1) 3

-- The actual native bounded augmentation computes both original cochain units.
example (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    DerivedCategory.Q.map (((F ⋙ G).mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.nativeBoundedInjectiveModelUnit K b)) ≫
        (canonicalCompositeNativeBoundedModelIso F G hInj K b).hom =
      canonicalCompositeComplexUnit F G K :=
  canonicalCompositeNativeBoundedModelIso_unit F G hInj K b

-- The actual sequential bounded and total connecting maps agree on a genuinely bounded input.
example (A : DerivedCategory.Plus C) :
    (H 3).map ((canonicalSequentialRightDerivedPlusTotalIso F G).hom.app
        (DerivedCategory.Plus.shiftedTruncationUpper A 2 (-1))) ≫
        (canonicalSequentialRightDerivedFunctor F G).shiftedTruncationConnecting A.obj 2 (-1) 3 =
      DerivedCategory.HomologySequence.δ (canonicalSequentialBoundedShiftedTriangle F G A 2 (-1))
        3 4 (by decide) ≫
        (H 4).map ((canonicalSequentialRightDerivedPlusTotalIso F G).hom.app
          (DerivedCategory.Plus.shiftedTruncationTail A 2 (-1))) :=
  canonicalSequentialBoundedConnecting_total_square F G A 2 (-1) 3

-- Independently earned estimates preserve both coefficient maps through the degree-four projection.
example (τ : F ⟶ F') (σ : G ⟶ G') (A : DerivedCategory C)
    (hF : F.RightDerivedVanishingAbove 1) (hG : G.RightDerivedVanishingAbove 2)
    (hF' : F'.RightDerivedVanishingAbove 2) (hG' : G'.RightDerivedVanishingAbove 2) :
    (H 4).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app (A⟦(2 : ℤ)⟧)) ≫
        (canonicalSequentialShiftedTailProjectionIso F' G' A 2 (-1) 2 2 hF' hG' 4 (by decide)).hom =
      (canonicalSequentialShiftedTailProjectionIso F G A 2 (-1) 1 2 hF hG 4 (by decide)).hom ≫
        (H 4).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((tC.truncGE 0).obj (A⟦(2 : ℤ)⟧))) :=
  canonicalSequentialShiftedTailProjectionIso_coefficient_naturality τ σ A 2 (-1)
    1 2 2 2 hF hG hF' hG' 4 (by decide) (by decide)

-- The actual smaller-to-literal cut map preserves the original sequential units.
example (A : CochainComplex C ℤ) :
    DerivedCategory.Q.map (((F ⋙ G).mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.nativeUpperCutTransition (A⟦(2 : ℤ)⟧) (-2) (-1) (by decide))) ≫
        canonicalCompositeShiftedTailComplexUnit F G A 2 (-1) =
      canonicalCompositeShiftedTailComplexUnit F G A 2 (-2) ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((tC.natTransTruncLEOfLE (-2) (-1) (by decide)).app
            ((DerivedCategory.Q.obj A)⟦(2 : ℤ)⟧)) :=
  canonicalCompositeShiftedTailComplexUnit_cut_square F G A 2 (-2) (-1) (by decide)

-- The original cochain map commutes with both actual smart-truncation cuts.
example {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    CochainComplex.truncLEMap f (-2) ≫
        CochainComplex.nativeUpperCutTransition B (-2) (-1) (by decide) =
      CochainComplex.nativeUpperCutTransition A (-2) (-1) (by decide) ≫
        CochainComplex.truncLEMap f (-1) :=
  CochainComplex.nativeUpperCutTransition_naturality f (-2) (-1) (by decide)

-- Both coefficient maps preserve the actual degree-three cohomology unit without a mapped-QI premise.
example (τ : F ⟶ F') (σ : G ⟶ G') (A : CochainComplex C ℤ) :
    HomologicalComplex.homologyMap
        (((canonicalCompositeCoefficientMap τ σ).mapHomologicalComplex (.up ℤ)).app
          ((A⟦(2 : ℤ)⟧).truncLE (-1))) 3 ≫
        canonicalCompositeShiftedTailCohomologyUnit F' G' A 2 (-1) 3 =
      canonicalCompositeShiftedTailCohomologyUnit F G A 2 (-1) 3 ≫
        (H 3).map ((canonicalSequentialRightDerivedCoefficientMap τ σ).app
          ((tC.truncLE (-1)).obj ((DerivedCategory.Q.obj A)⟦(2 : ℤ)⟧))) :=
  canonicalCompositeShiftedTailCohomologyUnit_coefficient_naturality τ σ A 2 (-1) 3

end MathlibExtTest.CanonicalCompositeFiniteCD

namespace MathlibExtTest.CompositeNativeAmplitudeBoundary

open DerivedCategory

variable [HasDerivedCategory.{wB} AddCommGrpCat.{0}]

-- The actual modulus-two output meets the d=4 bound and has nonzero degree three.
example : (shiftedTailBoundaryOutput ModTwoBoundary.M 4).IsLE 3 ∧
    ¬ IsZero ((homologyFunctor AddCommGrpCat.{0} 3).obj
      (shiftedTailBoundaryOutput ModTwoBoundary.M 4)) :=
  ModTwoBoundary.actual_dimensionFour_boundary

-- The same coefficient and literal shifted truncation have zero degree three at d=3.
example : IsZero ((homologyFunctor AddCommGrpCat.{0} 3).obj
    (shiftedTailBoundaryOutput ModTwoBoundary.M 3)) :=
  ModTwoBoundary.actual_dimensionThree_boundary

-- The genuine two-stage native shift composition realizes that same nonzero degree-three output.
example : ¬ IsZero ((homologyFunctor AddCommGrpCat.{0} 3).obj
    ((negativeAmplitudeShift (D := AddCommGrpCat.{0}) 2 ⋙ negativeAmplitudeShift 2).obj
      (shiftedTailBoundaryInput ModTwoBoundary.M))) := by
  intro hz
  let e := (homologyFunctor AddCommGrpCat.{0} 3).mapIso
    ((negativeAmplitudeShiftCompIso 2 2).app (shiftedTailBoundaryInput ModTwoBoundary.M))
  exact shiftedTailBoundary_dimensionFour_H3_not_zero ModTwoBoundary.M
    ModTwoBoundary.coefficient_not_isZero (IsZero.of_iso hz e.symm)

-- The stronger upper bound two is incompatible with the actual degree-three coefficient group.
example : ¬ (shiftedTailBoundaryOutput ModTwoBoundary.M 4).IsLE 2 :=
  shiftedTailBoundary_dimensionFour_not_isLE_two ModTwoBoundary.M ModTwoBoundary.coefficient_not_isZero

end MathlibExtTest.CompositeNativeAmplitudeBoundary
