/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntProductTotalBoundedDerivedComparison

/-!
# Derived images of the actual CE product total

The actual coefficient product total represents the same canonical total
right-derived value as its earned bounded injective model. The comparison
uses the existing localized augmentation and the existing universal unit
at that K-injective total. Its augmentation and certified-map squares are
equalities in the derived category.

The constructed comparison to the native bounded injective model represents
this same derived comparison. Composing with the existing bounded-to-total
natural isomorphism reads the native bounded right-derived value. All support
comes from an actual strict lower bound on the original terms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op]
  {A B : CochainComplex C ℤ}

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "qD" => HomotopyCategory.quotient D (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ LD
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh

/-- The existing termwise-coefficient factorization, read in the full derived category. -/
def coefficientDerivedChart (I : CochainComplex C ℤ) :
    LD.obj (qD.obj (Fc.obj I)) ≅ Fh.obj (qC.obj I) :=
  (LD.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app I)).symm

/-- The native coefficient factorization has its actual identity component. -/
@[simp]
theorem coefficientDerivedChart_hom (I : CochainComplex C ℤ) :
    (coefficientDerivedChart F I).hom = 𝟙 _ := by
  have hi : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app I = 𝟙 _ := by
    simpa only [Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id] using
      (F.mapHomotopyCategoryFactors (.up ℤ)).inv_hom_id_app I
  change LD.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app I) = 𝟙 _
  rw [hi, LD.map_id]

private theorem coefficientDerivedChart_naturality
    {I J : CochainComplex C ℤ} (t : I ⟶ J) :
    LD.map (qD.map (Fc.map t)) ≫ (coefficientDerivedChart F J).hom =
      (coefficientDerivedChart F I).hom ≫ Fh.map (qC.map t) := by
  simpa only [coefficientDerivedChart, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.symm_hom, Functor.comp_map, Functor.map_comp] using
    congrArg LD.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.naturality t)

/-- Localization of the actual constructed cochain quasi-isomorphism. -/
def mappedProductTotalNativeBoundedDerivedIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    LD.obj (qD.obj (F.rightMappedTotalInt A Q)) ≅
      LD.obj (qD.obj (Fc.obj (CochainComplex.nativeBoundedInjectiveModel A b))) := by
  let m := mappedProductTotalToNativeBounded F Q b
  letI : QuasiIso m := mappedProductTotalToNativeBounded_quasiIso F Q b
  exact Localization.isoOfHom LD (HomotopyCategory.quasiIso D (.up ℤ)) (qD.map m)
    (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)

/-- Both original coefficient augmentations are the same derived morphism
through the actual constructed comparison. -/
@[reassoc]
theorem mappedProductTotalNativeBoundedDerivedIso_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    LD.map (qD.map (Q.mappedProductTotalAugmentation F)) ≫
        (mappedProductTotalNativeBoundedDerivedIso F Q b).hom =
      LD.map (qD.map (Fc.map (CochainComplex.nativeBoundedInjectiveModelUnit A b))) := by
  change LD.map (qD.map (Q.mappedProductTotalAugmentation F)) ≫
    LD.map (qD.map (mappedProductTotalToNativeBounded F Q b)) = _
  rw [← LD.map_comp, ← qD.map_comp]
  exact congrArg LD.map (HomotopyCategory.eq_of_homotopy _ _
    (mappedProductTotalToNativeBounded_unitHomotopy F Q b))

/-- The actual derived-model comparison commutes with the actual maps on
the CE and native bounded models. -/
@[reassoc]
theorem mappedProductTotalNativeBoundedDerivedIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] :
    LD.map (qD.map (mappedProductTotalComplexMap F P Q w)) ≫
        (mappedProductTotalNativeBoundedDerivedIso F Q b').hom =
      (mappedProductTotalNativeBoundedDerivedIso F P b).hom ≫
        LD.map (qD.map (Fc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b'))) := by
  obtain ⟨h⟩ := mappedProductTotalToNativeBounded_naturalityHomotopy F P Q f w hw b b'
  change LD.map (qD.map (mappedProductTotalComplexMap F P Q w)) ≫
      LD.map (qD.map (mappedProductTotalToNativeBounded F Q b')) =
    LD.map (qD.map (mappedProductTotalToNativeBounded F P b)) ≫
      LD.map (qD.map (Fc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b')))
  rw [← LD.map_comp, ← LD.map_comp, ← qD.map_comp, ← qD.map_comp]
  exact congrArg LD.map (HomotopyCategory.eq_of_homotopy _ _ h)

private def actualProductTotalCanonicalIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    Fh.obj (qC.obj Q.productTotalComplex) ≅ RF.obj (LC.obj (qC.obj A)) := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  letI : Q.productTotalComplex.IsKInjective := Q.productTotalComplex_isKInjective b
    (fun p hp => A.isZero_of_isStrictlyGE b p hp)
  exact Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF Q.productTotalAugmentation

/-- The derived image of the literal mapped CE product total represents
the actual canonical total right-derived value of the original input. -/
def mappedProductTotalCanonicalDerivedIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    LD.obj (qD.obj (F.rightMappedTotalInt A Q)) ≅ RF.obj (LC.obj (qC.obj A)) :=
  LD.mapIso (qD.mapIso (productTotalCoefficientIso F Q).symm) ≪≫
    coefficientDerivedChart F Q.productTotalComplex ≪≫ actualProductTotalCanonicalIso F Q b

/-- The actual mapped CE augmentation followed by model agreement is
the existing universal unit, with its existing coefficient chart. -/
@[reassoc]
theorem mappedProductTotalCanonicalDerivedIso_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    LD.map (qD.map (Q.mappedProductTotalAugmentation F)) ≫
        (mappedProductTotalCanonicalDerivedIso F Q b).hom =
      (coefficientDerivedChart F A).hom ≫ ηF.app (qC.obj A) := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  letI : Q.productTotalComplex.IsKInjective := Q.productTotalComplex_isKInjective b
    (fun p hp => A.isZero_of_isStrictlyGE b p hp)
  dsimp only [mappedProductTotalCanonicalDerivedIso, actualProductTotalCanonicalIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, ← LD.map_comp, ← qD.map_comp,
    productTotalCoefficientIso_inv_augmentation,
    coefficientDerivedChart_naturality, Category.assoc,
    Functor.rightDerivedKInjectiveModelIso_unit]

/-- The full derived comparison retains the actual certified CE map
and the actual canonical total derived map of the original input. -/
@[reassoc]
theorem mappedProductTotalCanonicalDerivedIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] :
    LD.map (qD.map (mappedProductTotalComplexMap F P Q w)) ≫
        (mappedProductTotalCanonicalDerivedIso F Q b').hom =
      (mappedProductTotalCanonicalDerivedIso F P b).hom ≫ RF.map (LC.map (qC.map f)) := by
  letI : QuasiIso P.productTotalAugmentation :=
    P.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b'
  letI : P.productTotalComplex.IsKInjective := P.productTotalComplex_isKInjective b
    (fun p hp => A.isZero_of_isStrictlyGE b p hp)
  letI : Q.productTotalComplex.IsKInjective := Q.productTotalComplex_isKInjective b'
    (fun p hp => B.isZero_of_isStrictlyGE b' p hp)
  dsimp only [mappedProductTotalCanonicalDerivedIso, actualProductTotalCanonicalIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, ← LD.map_comp, ← qD.map_comp,
    productTotalCoefficientIso_inv_naturality, qD.map_comp, LD.map_comp,
    Category.assoc, coefficientDerivedChart_naturality, Category.assoc]
  rw [Functor.rightDerivedKInjectiveModelIso_naturality Fh LC RF ηF f
    (productTotalComplexMap P Q w) P.productTotalAugmentation Q.productTotalAugmentation
    (productTotalComplexMap_augmentation P Q f w hw)]
  simp only [Category.assoc]

/-- The native bounded right-derived value is read through the same
existing bounded-to-total natural isomorphism. -/
def mappedProductTotalBoundedDerivedIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    LD.obj (qD.obj (F.rightMappedTotalInt A Q)) ≅
      F.rightDerivedFunctorPlusIntoFull.obj (Functor.boundedComplexDerivedPlus A b) :=
  mappedProductTotalCanonicalDerivedIso F Q b ≪≫
    ((F.rightDerivedFunctorPlusTotalIso).app (Functor.boundedComplexDerivedPlus A b)).symm

/-- The bounded derived comparison retains the same actual input map. -/
@[reassoc]
theorem mappedProductTotalBoundedDerivedIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] :
    LD.map (qD.map (mappedProductTotalComplexMap F P Q w)) ≫
        (mappedProductTotalBoundedDerivedIso F Q b').hom =
      (mappedProductTotalBoundedDerivedIso F P b).hom ≫
        F.rightDerivedFunctorPlusIntoFull.map (Functor.boundedComplexDerivedPlusMap f b b') := by
  have hδ := (F.rightDerivedFunctorPlusTotalIso).inv.naturality
    (Functor.boundedComplexDerivedPlusMap f b b')
  dsimp only [mappedProductTotalBoundedDerivedIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, mappedProductTotalCanonicalDerivedIso_naturality F P Q f w hw b b',
    Category.assoc]
  simpa only [Functor.comp_map, Functor.boundedComplexDerivedPlusMap] using
    congrArg (fun g => (mappedProductTotalCanonicalDerivedIso F P b).hom ≫ g) hδ

private theorem actualProductTotalCanonicalIso_nativeBounded
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    Fh.map (qC.map (productTotalToNativeBounded Q b)) ≫
        (Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF
          (CochainComplex.nativeBoundedInjectiveModelUnit A b)).hom =
      (actualProductTotalCanonicalIso F Q b).hom := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  letI : Q.productTotalComplex.IsKInjective := Q.productTotalComplex_isKInjective b
    (fun p hp => A.isZero_of_isStrictlyGE b p hp)
  let u := CochainComplex.nativeBoundedInjectiveModelUnit A b
  let t := productTotalToNativeBounded Q b
  let e := RF.mapIso (Localization.isoOfHom LC (HomotopyCategory.quasiIso C (.up ℤ))
    (qC.map u) (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance))
  have hq : qC.map Q.productTotalAugmentation ≫ qC.map t = qC.map u :=
    productTotalToNativeBounded_unit Q b
  have hL : LC.map (qC.map Q.productTotalAugmentation) ≫ LC.map (qC.map t) =
      LC.map (qC.map u) := by rw [← LC.map_comp, hq]
  have hR : RF.map (LC.map (qC.map Q.productTotalAugmentation)) ≫
      RF.map (LC.map (qC.map t)) = RF.map (LC.map (qC.map u)) := by
    rw [← RF.map_comp, hL]
  apply (cancel_mono e.hom).1
  change (Fh.map (qC.map t) ≫
      (Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF u).hom) ≫
        RF.map (LC.map (qC.map u)) =
    (Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF Q.productTotalAugmentation).hom ≫
      RF.map (LC.map (qC.map u))
  rw [Category.assoc, Functor.rightDerivedKInjectiveModelIso_localized_unit]
  calc
    Fh.map (qC.map t) ≫ ηF.app (qC.obj (CochainComplex.nativeBoundedInjectiveModel A b)) =
        ηF.app (qC.obj Q.productTotalComplex) ≫ RF.map (LC.map (qC.map t)) :=
      ηF.naturality (qC.map t)
    _ = ((Functor.rightDerivedKInjectiveModelIso Fh LC RF ηF Q.productTotalAugmentation).
        hom ≫ RF.map (LC.map (qC.map Q.productTotalAugmentation))) ≫
          RF.map (LC.map (qC.map t)) := by
      rw [Functor.rightDerivedKInjectiveModelIso_localized_unit]
    _ = _ := by rw [Category.assoc, hR]

/-- The constructed cochain map to the actual native bounded model computes
the same full canonical comparison through the existing bounded-to-total chart. -/
theorem mappedProductTotalCanonicalDerivedIso_nativeBounded
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    mappedProductTotalNativeBoundedDerivedIso F Q b ≪≫
        coefficientDerivedChart F (CochainComplex.nativeBoundedInjectiveModel A b) ≪≫
        F.rightDerivedFunctorPlusBoundedModelIso A b ≪≫
        (F.rightDerivedFunctorPlusTotalIso).app (Functor.boundedComplexDerivedPlus A b) =
      mappedProductTotalCanonicalDerivedIso F Q b := by
  apply Iso.ext
  dsimp only [mappedProductTotalNativeBoundedDerivedIso, mappedProductTotalCanonicalDerivedIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, Functor.rightDerivedFunctorPlusBoundedModelIso_total]
  dsimp only [mappedProductTotalToNativeBounded]
  rw [qD.map_comp, LD.map_comp, Category.assoc, coefficientDerivedChart_naturality,
    Category.assoc, actualProductTotalCanonicalIso_nativeBounded]
  simp only [Category.assoc]

end CochainComplex.InjectiveCartanEilenbergResolutionInt
