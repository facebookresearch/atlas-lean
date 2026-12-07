/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalSequentialPlusTotalComparison

/-!
# Actual model and augmentation computation for sequential derivation

The existing K-injective model comparison uses the original quasi-isomorphic
augmentation and the actual universal unit at its target. If the intermediate
coefficient image is K-injective, the native derived-composition comparison
then computes the sequential model. Its mapped augmentation is the same
original two-step canonical cochain unit, with no coefficient exactness.

Native bounded models supply this intermediate hypothesis under preservation
of injective objects. A supplied functorial source factory supplies the
literal shifted-tail models; computation requires K-injectivity of their
actual intermediate images. Finite-CD vanishing is earned separately by the
two existing factories and transported through this computed comparison.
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

/-- The existing model comparison read through the actual cochain localization charts. -/
def canonicalDerivedKInjectiveCoefficientModelIso
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] :
    DerivedCategory.Q.obj (Fc.obj I) ≅ RF.obj (DerivedCategory.Q.obj K) :=
  (DerivedCategory.quotientCompQhIso D).symm.app (Fc.obj I) ≪≫
    rightDerivedKInjectiveModelIso Fh LC RF ηF u ≪≫
    RF.mapIso ((DerivedCategory.quotientCompQhIso C).app K)

/-- The mapped augmentation is the original canonical cochain unit. -/
@[reassoc]
theorem canonicalDerivedKInjectiveCoefficientModelIso_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] :
    DerivedCategory.Q.map (Fc.map u) ≫
        (canonicalDerivedKInjectiveCoefficientModelIso F u).hom =
      F.canonicalTotalRightDerivedComplexUnit K := by
  have h := (DerivedCategory.quotientCompQhIso D).inv.naturality (Fc.map u)
  dsimp only [canonicalDerivedKInjectiveCoefficientModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, canonicalTotalRightDerivedComplexUnit]
  simp only [Category.assoc]
  rw [(DerivedCategory.quotientCompQhIso D).inv.naturality_assoc (Fc.map u),
    rightDerivedKInjectiveModelIso_unit_assoc]

/-- The same actual source/model square gives the original derived map. -/
@[reassoc]
theorem canonicalDerivedKInjectiveCoefficientModelIso_naturality
    {K L I J : CochainComplex C ℤ} (f : K ⟶ L) (t : I ⟶ J)
    (u : K ⟶ I) (v : L ⟶ J) [QuasiIso u] [QuasiIso v] [I.IsKInjective] [J.IsKInjective]
    (h : u ≫ t = f ≫ v) :
    DerivedCategory.Q.map (Fc.map t) ≫ (canonicalDerivedKInjectiveCoefficientModelIso F v).hom =
      (canonicalDerivedKInjectiveCoefficientModelIso F u).hom ≫ RF.map (DerivedCategory.Q.map f) := by
  have hD := (DerivedCategory.quotientCompQhIso D).inv.naturality (Fc.map t)
  have hC := (DerivedCategory.quotientCompQhIso C).hom.naturality f
  dsimp only [canonicalDerivedKInjectiveCoefficientModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [(DerivedCategory.quotientCompQhIso D).inv.naturality_assoc (Fc.map t),
    rightDerivedKInjectiveModelIso_naturality_assoc Fh LC RF ηF f t u v h,
    ← RF.map_comp, hC, RF.map_comp]
  simp only [Category.assoc]

/-- The native composition comparison computes the same supplied model in sequential derivation. -/
def canonicalCompositeKInjectiveModelIso
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    [(Fc.obj I).IsKInjective] :
    DerivedCategory.Q.obj (FGc.obj I) ≅
      (canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K) := by
  letI := canonicalRightDerivedCompositionMap_isIso_of_model F G u
  exact canonicalDerivedKInjectiveCoefficientModelIso (F ⋙ G) u ≪≫
    asIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K))

/-- Computation of the same actual mapped augmentation retains both original cochain units. -/
@[reassoc]
theorem canonicalCompositeKInjectiveModelIso_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective]
    [(Fc.obj I).IsKInjective] :
    DerivedCategory.Q.map (FGc.map u) ≫ (canonicalCompositeKInjectiveModelIso F G u).hom =
      canonicalCompositeComplexUnit F G K := by
  dsimp only [canonicalCompositeKInjectiveModelIso, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, canonicalDerivedKInjectiveCoefficientModelIso_unit,
    canonicalRightDerivedCompositionMap_cochain_unit]

/-- Actual maps between the supplied models are the same sequential derived maps. -/
@[reassoc]
theorem canonicalCompositeKInjectiveModelIso_naturality
    {K L I J : CochainComplex C ℤ} (f : K ⟶ L) (t : I ⟶ J)
    (u : K ⟶ I) (v : L ⟶ J) [QuasiIso u] [QuasiIso v] [I.IsKInjective] [J.IsKInjective]
    [(Fc.obj I).IsKInjective] [(Fc.obj J).IsKInjective] (h : u ≫ t = f ≫ v) :
    DerivedCategory.Q.map (FGc.map t) ≫ (canonicalCompositeKInjectiveModelIso F G v).hom =
      (canonicalCompositeKInjectiveModelIso F G u).hom ≫
        (canonicalSequentialRightDerivedFunctor F G).map (DerivedCategory.Q.map f) := by
  dsimp only [canonicalCompositeKInjectiveModelIso, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, canonicalDerivedKInjectiveCoefficientModelIso_naturality
    (F ⋙ G) f t u v h, Category.assoc,
    (canonicalRightDerivedCompositionMap F G).naturality]
  simp only [Category.assoc]

/-- Native bounded model computation, with intermediate KI earned from actual injective preservation. -/
def canonicalCompositeNativeBoundedModelIso
    (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    DerivedCategory.Q.obj (FGc.obj (CochainComplex.nativeBoundedInjectiveModel K b)) ≅
      (canonicalSequentialRightDerivedFunctor F G).obj (DerivedCategory.Q.obj K) := by
  letI := image_nativeBoundedModel_isKInjective F hInj K b
  exact canonicalCompositeKInjectiveModelIso F G (CochainComplex.nativeBoundedInjectiveModelUnit K b)

/-- The original native bounded augmentation gives the same sequential cochain unit. -/
@[reassoc]
theorem canonicalCompositeNativeBoundedModelIso_unit
    (hInj : ∀ X : C, Injective X → Injective (F.obj X))
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    DerivedCategory.Q.map (FGc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b)) ≫
        (canonicalCompositeNativeBoundedModelIso F G hInj K b).hom =
      canonicalCompositeComplexUnit F G K := by
  letI := image_nativeBoundedModel_isKInjective F hInj K b
  exact canonicalCompositeKInjectiveModelIso_unit F G (CochainComplex.nativeBoundedInjectiveModelUnit K b)

/-- The actual supplied factory computes the literal shift-first upper tail. -/
def canonicalCompositeShiftedTailFactoryModelIso
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.obj (FGc.obj (κ.functor.obj ((A⟦s⟧).truncLE b))) ≅
      (canonicalSequentialRightDerivedFunctor F G).obj
        ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj (DerivedCategory.Q.obj A)) := by
  let T := (A⟦s⟧).truncLE b
  letI : QuasiIso (κ.unit.app T) := κ.quasiIso T
  letI : (κ.functor.obj T).IsKInjective := κ.kInjective T
  letI : (Fc.obj (κ.functor.obj T)).IsKInjective := hFκ T
  exact canonicalCompositeKInjectiveModelIso F G (κ.unit.app T) ≪≫
    (canonicalSequentialRightDerivedFunctor F G).mapIso
      (CochainComplex.shiftedUpperTruncationDerivedIso A s b)

/-- The original factory augmentation computes the same literal shifted-tail unit. -/
@[reassoc]
theorem canonicalCompositeShiftedTailFactoryModelIso_unit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    (A : CochainComplex C ℤ) (s b : ℤ) :
    DerivedCategory.Q.map (FGc.map (κ.unit.app ((A⟦s⟧).truncLE b))) ≫
        (canonicalCompositeShiftedTailFactoryModelIso F G κ hFκ A s b).hom =
      canonicalCompositeShiftedTailComplexUnit F G A s b := by
  let T := (A⟦s⟧).truncLE b
  letI : QuasiIso (κ.unit.app T) := κ.quasiIso T
  letI : (κ.functor.obj T).IsKInjective := κ.kInjective T
  letI : (Fc.obj (κ.functor.obj T)).IsKInjective := hFκ T
  dsimp only [canonicalCompositeShiftedTailFactoryModelIso, Iso.trans_hom,
    Functor.mapIso_hom, canonicalCompositeShiftedTailComplexUnit]
  rw [← Category.assoc, canonicalCompositeKInjectiveModelIso_unit]

/-- The original input map lifts through the actual factory and retains both augmentation squares. -/
@[reassoc]
theorem canonicalCompositeShiftedTailFactoryModelIso_naturality
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) :
    DerivedCategory.Q.map (FGc.map (κ.functor.map
        ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f))) ≫
        (canonicalCompositeShiftedTailFactoryModelIso F G κ hFκ B s b).hom =
      (canonicalCompositeShiftedTailFactoryModelIso F G κ hFκ A s b).hom ≫
        (canonicalSequentialRightDerivedFunctor F G).map
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).map (DerivedCategory.Q.map f)) := by
  let T := (A⟦s⟧).truncLE b
  let T' := (B⟦s⟧).truncLE b
  let g := (CochainComplex.shiftedUpperTruncationFunctor C s b).map f
  letI : QuasiIso (κ.unit.app T) := κ.quasiIso T
  letI : QuasiIso (κ.unit.app T') := κ.quasiIso T'
  letI : (κ.functor.obj T).IsKInjective := κ.kInjective T
  letI : (κ.functor.obj T').IsKInjective := κ.kInjective T'
  letI : (Fc.obj (κ.functor.obj T)).IsKInjective := hFκ T
  letI : (Fc.obj (κ.functor.obj T')).IsKInjective := hFκ T'
  dsimp only [canonicalCompositeShiftedTailFactoryModelIso, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [canonicalCompositeKInjectiveModelIso_naturality_assoc F G g (κ.functor.map g)
    (κ.unit.app T) (κ.unit.app T') (κ.unit.naturality g).symm,
    ← Functor.map_comp, CochainComplex.shiftedUpperTruncationDerivedIso_naturality,
    Functor.map_comp]
  simp only [Category.assoc]

/-- The actual original coefficient cohomology unit on the literal shifted upper tail. -/
def canonicalCompositeShiftedTailCohomologyUnit
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    (FGc.obj ((A⟦s⟧).truncLE b)).homology n ⟶
      (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj
        ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj (DerivedCategory.Q.obj A))) :=
  (DerivedCategory.homologyFunctorFactors E n).inv.app _ ≫
    (H n).map (canonicalCompositeShiftedTailComplexUnit F G A s b)

/-- The existing native homology chart reads the actual supplied coefficient model. -/
def canonicalCompositeShiftedTailFactoryCohomologyIso
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    (FGc.obj (κ.functor.obj ((A⟦s⟧).truncLE b))).homology n ≅
      (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj
        ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).obj (DerivedCategory.Q.obj A))) :=
  (DerivedCategory.homologyFunctorFactors E n).symm.app _ ≪≫
    (H n).mapIso (canonicalCompositeShiftedTailFactoryModelIso F G κ hFκ A s b)

/-- The actual mapped augmentation preserves the original cohomology unit, without a mapped-QI premise. -/
@[reassoc]
theorem canonicalCompositeShiftedTailFactoryCohomologyIso_unit
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    (A : CochainComplex C ℤ) (s b n : ℤ) :
    HomologicalComplex.homologyMap (FGc.map (κ.unit.app ((A⟦s⟧).truncLE b))) n ≫
        (canonicalCompositeShiftedTailFactoryCohomologyIso F G κ hFκ A s b n).hom =
      canonicalCompositeShiftedTailCohomologyUnit F G A s b n := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (FGc.map (κ.unit.app ((A⟦s⟧).truncLE b)))
  dsimp only [canonicalCompositeShiftedTailFactoryCohomologyIso,
    canonicalCompositeShiftedTailCohomologyUnit, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    canonicalCompositeShiftedTailFactoryModelIso_unit]

/-- The actual model cohomology map is the same literal derived-tail map. -/
@[reassoc]
theorem canonicalCompositeShiftedTailFactoryCohomologyIso_naturality
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b n : ℤ) :
    HomologicalComplex.homologyMap (FGc.map (κ.functor.map
        ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f))) n ≫
        (canonicalCompositeShiftedTailFactoryCohomologyIso F G κ hFκ B s b n).hom =
      (canonicalCompositeShiftedTailFactoryCohomologyIso F G κ hFκ A s b n).hom ≫
        (H n).map ((canonicalSequentialRightDerivedFunctor F G).map
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).map (DerivedCategory.Q.map f))) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (FGc.map (κ.functor.map ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f)))
  dsimp only [canonicalCompositeShiftedTailFactoryCohomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    canonicalCompositeShiftedTailFactoryModelIso_naturality, (H n).map_comp]
  simp only [Category.assoc]

/-- Original cochain morphisms preserve the same actual cohomology units. -/
@[reassoc]
theorem canonicalCompositeShiftedTailCohomologyUnit_naturality
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b n : ℤ) :
    HomologicalComplex.homologyMap
        (FGc.map ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f)) n ≫
        canonicalCompositeShiftedTailCohomologyUnit F G B s b n =
      canonicalCompositeShiftedTailCohomologyUnit F G A s b n ≫
        (H n).map ((canonicalSequentialRightDerivedFunctor F G).map
          ((CochainComplex.shiftedUpperDerivedTruncationFunctor s b).map (DerivedCategory.Q.map f))) := by
  have hf := (DerivedCategory.homologyFunctorFactors E n).inv.naturality
    (FGc.map ((CochainComplex.shiftedUpperTruncationFunctor C s b).map f))
  dsimp only [canonicalCompositeShiftedTailCohomologyUnit]
  rw [← Category.assoc, hf, Category.assoc, ← (H n).map_comp,
    canonicalCompositeShiftedTailComplexUnit_naturality, (H n).map_comp]
  simp only [Category.assoc]

/-- The two actual finite-CD estimates earn vanishing on that same coefficient model. -/
theorem canonicalCompositeShiftedTailFactoryModel_isZero_above
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (hFκ : ∀ K : CochainComplex C ℤ, (Fc.obj (κ.functor.obj K)).IsKInjective)
    (A : CochainComplex C ℤ) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsZero ((FGc.obj (κ.functor.obj ((A⟦s⟧).truncLE b))).homology n) :=
  IsZero.of_iso (canonicalSequentialShiftedTail_isZero_above F G
    (DerivedCategory.Q.obj A) s b dF dG hF hG n hn)
    (canonicalCompositeShiftedTailFactoryCohomologyIso F G κ hFκ A s b n)

end CategoryTheory.Functor
