/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightAcyclicNoninjectiveIdentityCoefficients

/-!
# Cohomology units and model maps for acyclic-image composition

Native homology charts read the actual augmentation comparison as a
cohomology computation. The mapped augmentation remains the original unit,
even when its coefficient image is not a quasi-isomorphism. Native bounded
model maps retain their augmentation homotopies and give the same original
derived maps.

The weak injective-to-acyclic hypothesis is used only to earn the comparison;
the unit and naturality equations use that same actual map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

local notation "Gc" => G.mapHomologicalComplex (.up ℤ)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "H" => DerivedCategory.homologyFunctor E

/-- The original canonical cohomology unit on a coefficient complex. -/
def boundedAcyclicOriginalCohomologyUnit (K : CochainComplex D ℤ) (n : ℤ) :
    (Gc.obj K).homology n ⟶ (H n).obj (RG.obj (DerivedCategory.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors E n).inv.app _ ≫
    (H n).map (G.canonicalTotalRightDerivedComplexUnit K)

/-- An actual bounded acyclic augmentation computes that same original cohomology unit. -/
def boundedRightAcyclicAugmentationCohomologyIso
    {K J : CochainComplex D ℤ} (u : K ⟶ J) [QuasiIso u]
    (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) (n : ℤ) :
    (Gc.obj J).homology n ≅ (H n).obj (RG.obj (DerivedCategory.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors E n).symm.app _ ≪≫
    (H n).mapIso (boundedRightAcyclicAugmentationModelIso G u hJ hacy)

/-- The actual mapped augmentation gives the original unit; no coefficient-image QI is assumed. -/
@[reassoc]
theorem boundedRightAcyclicAugmentationCohomologyIso_unit
    {K J : CochainComplex D ℤ} (u : K ⟶ J) [QuasiIso u]
    (hJ : CochainComplex.plus D J)
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i)) (n : ℤ) :
    HomologicalComplex.homologyMap (Gc.map u) n ≫
        (boundedRightAcyclicAugmentationCohomologyIso G u hJ hacy n).hom =
      boundedAcyclicOriginalCohomologyUnit G K n := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality (Gc.map u)
  dsimp only [boundedRightAcyclicAugmentationCohomologyIso, boundedAcyclicOriginalCohomologyUnit,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    boundedRightAcyclicAugmentationModelIso_unit]

/-- Original source/model maps remain the same maps after the cohomology computation. -/
@[reassoc]
theorem boundedRightAcyclicAugmentationCohomologyIso_naturality
    {K L J J' : CochainComplex D ℤ} (f : K ⟶ L) (t : J ⟶ J')
    (u : K ⟶ J) (v : L ⟶ J') [QuasiIso u] [QuasiIso v]
    (hJ : CochainComplex.plus D J) (hJ' : CochainComplex.plus D J')
    (hacy : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J.X i))
    (hacy' : ∀ i : ℤ, PositiveRightDerivedAcyclic G (J'.X i))
    (h : u ≫ t = f ≫ v) (n : ℤ) :
    HomologicalComplex.homologyMap (Gc.map t) n ≫
        (boundedRightAcyclicAugmentationCohomologyIso G v hJ' hacy' n).hom =
      (boundedRightAcyclicAugmentationCohomologyIso G u hJ hacy n).hom ≫
        (H n).map (RG.map (DerivedCategory.Q.map f)) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality (Gc.map t)
  dsimp only [boundedRightAcyclicAugmentationCohomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    boundedRightAcyclicAugmentationModelIso_naturality G f t u v hJ hJ' hacy hacy' h,
    (H n).map_comp]
  simp only [Category.assoc]

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  (F : C ⥤ D) [F.Additive]

local notation "FGc" => (F ⋙ G).mapHomologicalComplex (.up ℤ)

/-- The original sequential cohomology unit uses the actual two-stage cochain unit. -/
def grothendieckOriginalSequentialCohomologyUnit (K : CochainComplex C ℤ) (n : ℤ) :
    (FGc.obj K).homology n ⟶
      (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors E n).inv.app _ ≫
    (H n).map (canonicalCompositeComplexUnit F G K)

/-- The actual native bounded augmentation retains both original units in cohomology. -/
@[reassoc]
theorem grothendieckNativeBoundedModelCohomologyIso_unit
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    HomologicalComplex.homologyMap
        (FGc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b)) n ≫
        (grothendieckNativeBoundedModelCohomologyIso F G hFG K b n).hom =
      grothendieckOriginalSequentialCohomologyUnit G F K n := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (FGc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b))
  dsimp only [grothendieckNativeBoundedModelCohomologyIso,
    grothendieckOriginalSequentialCohomologyUnit, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    grothendieckNativeBoundedModelIso_unit]

/-- Original cochain morphisms preserve the same sequential cohomology units. -/
@[reassoc]
theorem grothendieckOriginalSequentialCohomologyUnit_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap (FGc.map f) n ≫
        grothendieckOriginalSequentialCohomologyUnit G F L n =
      grothendieckOriginalSequentialCohomologyUnit G F K n ≫
        (H n).map ((canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f)) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality (FGc.map f)
  dsimp only [grothendieckOriginalSequentialCohomologyUnit]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    canonicalCompositeComplexUnit_naturality, (H n).map_comp]
  simp only [Category.assoc]

/-- The old injective-image cohomology computation is the same actual specialization. -/
theorem grothendieckNativeBoundedModelCohomologyIso_eq_injective_specialization
    (hInj : ∀ I : C, Injective I → Injective (F.obj I))
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    grothendieckNativeBoundedModelCohomologyIso F G
        (injectivesMapToRightAcyclic_of_preserves_injectives F G hInj) K b n =
      (DerivedCategory.homologyFunctorFactors E n).symm.app _ ≪≫
        (H n).mapIso (canonicalCompositeNativeBoundedModelIso F G hInj K b) := by
  dsimp only [grothendieckNativeBoundedModelCohomologyIso]
  rw [grothendieckNativeBoundedModelIso_eq_injective_specialization]

end CategoryTheory.Functor
