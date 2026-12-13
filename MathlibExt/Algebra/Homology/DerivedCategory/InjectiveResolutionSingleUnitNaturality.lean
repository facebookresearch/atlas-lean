/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionSingleReaderUnit

/-!
# Coefficient naturality of the bounded-derived single-object unit

The augmentation into an actual injective resolution and the native derived-unit
coefficient equation give the coefficient square for the bounded-derived single-object
unit. For left-exact coefficient functors, inverting that same unit gives the coefficient
square for the existing degree-zero single-object reader.
-/

@[expose] public noncomputable section

universe uI uJ uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.NatTrans

/-- The canonical comparison between coefficient application and extension by zero
commutes with a natural transformation of coefficient functors. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_naturality
    {ι : Type uI} {ι' : Type uJ} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (e : c.Embedding c') (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexExtendIso e).hom.app K ≫
        (α.mapHomologicalComplex c').app (K.extend e) =
      (e.extendFunctor D).map ((α.mapHomologicalComplex c).app K) ≫
        (G.mapHomologicalComplexExtendIso e).hom.app K := by
  ext i'
  by_cases h : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := h
    let uF := ((F.mapHomologicalComplexExtendIso e).hom.app K).f i'
    let uG := ((G.mapHomologicalComplexExtendIso e).hom.app K).f i'
    let δ := (α.mapHomologicalComplex c).app K
    have hF : uF ≫ F.map (K.extendXIso e hi).hom =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom :=
      F.mapHomologicalComplexExtendIso_hom_app_f e K i i' hi
    have hG : uG ≫ G.map (K.extendXIso e hi).hom =
        (((G.mapHomologicalComplex c).obj K).extendXIso e hi).hom :=
      G.mapHomologicalComplexExtendIso_hom_app_f e K i i' hi
    apply (cancel_mono (G.map (K.extendXIso e hi).hom)).1
    change (uF ≫ α.app ((K.extend e).X i')) ≫ G.map (K.extendXIso e hi).hom =
      ((extendMap δ e).f i' ≫ uG) ≫ G.map (K.extendXIso e hi).hom
    calc
      _ = (uF ≫ F.map (K.extendXIso e hi).hom) ≫ α.app (K.X i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun f => uF ≫ f) (α.naturality (K.extendXIso e hi).hom).symm).trans
            (Category.assoc _ _ _).symm)
      _ = (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫ α.app (K.X i) :=
        congrArg (fun f => f ≫ α.app (K.X i)) hF
      _ = (extendMap δ e).f i' ≫
          (((G.mapHomologicalComplex c).obj K).extendXIso e hi).hom := by
        simp only [extendMap_f δ e hi, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := (congrArg (fun f => (extendMap δ e).f i' ≫ f) hG.symm).trans
        (Category.assoc _ _ _).symm
  · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i'
      (fun i hi => h ⟨i, hi⟩)).eq_of_src _ _

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The canonical extension-by-zero cohomology reader of an injective resolution
commutes with a coefficient natural transformation. -/
@[reassoc]
theorem coefficientExtendHomologyIso_naturality
    {X : C} (I : InjectiveResolution X) (p : ℕ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        (I.coefficientExtendHomologyIso G p).hom =
      (I.coefficientExtendHomologyIso F p).hom ≫
        homologyMap ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) p := by
  let e := ComplexShape.embeddingUpNat
  let uF := F.mapHomologicalComplexExtendIso e
  let uG := G.mapHomologicalComplexExtendIso e
  let δ := (α.mapHomologicalComplex (.up ℕ)).app I.cocomplex
  let δ' := (α.mapHomologicalComplex (.up ℤ)).app I.cochainComplex
  let δe := (e.extendFunctor D).map δ
  let H := HomologicalComplex.homologyFunctor D (.up ℤ) (p : ℤ)
  let N := HomologicalComplex.homologyFunctor D (.up ℕ) p
  let eF := ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso e
    (rfl : e.f p = (p : ℤ))
  let eG := ((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso e
    (rfl : e.f p = (p : ℤ))
  have hInv : δ' ≫ uG.inv.app I.cocomplex = uF.inv.app I.cocomplex ≫ δe := by
    apply (cancel_mono (uG.hom.app I.cocomplex)).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [← α.mapHomologicalComplexExtendIso_naturality e I.cocomplex]
    simp only [Iso.inv_hom_id_app_assoc, Category.id_comp]
  have hH : H.map δ' ≫ H.map (uG.inv.app I.cocomplex) =
      H.map (uF.inv.app I.cocomplex) ≫ H.map δe :=
    (H.map_comp _ _).symm.trans ((H.congr_map hInv).trans (H.map_comp _ _))
  have he : H.map δe ≫ eG.hom = eF.hom ≫ N.map δ :=
    extendHomologyIso_hom_naturality δ e (rfl : e.f p = (p : ℤ))
  change H.map δ' ≫ (H.map (uG.inv.app I.cocomplex) ≫ eG.hom) =
    (H.map (uF.inv.app I.cocomplex) ≫ eF.hom) ≫ N.map δ
  calc
    _ = (H.map δ' ≫ H.map (uG.inv.app I.cocomplex)) ≫ eG.hom :=
      (Category.assoc _ _ _).symm
    _ = (H.map (uF.inv.app I.cocomplex) ≫ H.map δe) ≫ eG.hom :=
      congrArg (fun f => f ≫ eG.hom) hH
    _ = H.map (uF.inv.app I.cocomplex) ≫ (H.map δe ≫ eG.hom) :=
      Category.assoc _ _ _
    _ = H.map (uF.inv.app I.cocomplex) ≫ (eF.hom ≫ N.map δ) :=
      congrArg (fun f => H.map (uF.inv.app I.cocomplex) ≫ f) he
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual bounded-derived injective-resolution comparison commutes with the
native coefficient transformation. -/
@[reassoc]
theorem plusSingleModelIso_naturality
    {X : C} (I : InjectiveResolution X) :
    DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app I.cochainPlusModel) ≫
        (I.plusSingleModelIso G).hom =
      (I.plusSingleModelIso F).hom ≫
        α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X) := by
  simp only [InjectiveResolution.plusSingleModelIso,
    Functor.boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc]
  rw [← α.rightDerivedFunctorPlus_fac_app_assoc,
    ← α.rightDerivedFunctorPlus.naturality_assoc,
    ← α.rightDerivedFunctorPlus.naturality]

/-- Cohomology of the actual injective-resolution comparison commutes with the
right-derived coefficient transformation in every degree. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_naturality
    {X : C} (I : InjectiveResolution X) (n : ℤ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) n ≫
        (I.plusSingleModelCohomologyIso G n).hom =
      (I.plusSingleModelCohomologyIso F n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let R := HomologicalComplex.homologyFunctor D (.up ℤ) n
  let δ := α.mapCochainComplexPlus.app I.cochainPlusModel
  let eF := (DerivedCategory.homologyFunctorFactors D n).inv.app
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex)
  let eG := (DerivedCategory.homologyFunctorFactors D n).inv.app
    ((G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex)
  have hfac : R.map δ.hom ≫ eG = eF ≫ H.map (DerivedCategory.Plus.Q.map δ) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.naturality δ.hom
  have hm : H.map (DerivedCategory.Plus.Q.map δ) ≫ H.map (I.plusSingleModelIso G).hom =
      H.map (I.plusSingleModelIso F).hom ≫
        H.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (α.plusSingleModelIso_naturality I)).trans (H.map_comp _ _))
  rw [I.plusSingleModelCohomologyIso_hom G n, I.plusSingleModelCohomologyIso_hom F n]
  change R.map δ.hom ≫ (eG ≫ H.map (I.plusSingleModelIso G).hom) =
    (eF ≫ H.map (I.plusSingleModelIso F).hom) ≫
      H.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))
  calc
    _ = (R.map δ.hom ≫ eG) ≫ H.map (I.plusSingleModelIso G).hom :=
      (Category.assoc _ _ _).symm
    _ = (eF ≫ H.map (DerivedCategory.Plus.Q.map δ)) ≫
        H.map (I.plusSingleModelIso G).hom :=
      congrArg (fun f => f ≫ H.map (I.plusSingleModelIso G).hom) hfac
    _ = eF ≫ (H.map (DerivedCategory.Plus.Q.map δ) ≫ H.map (I.plusSingleModelIso G).hom) :=
      Category.assoc _ _ _
    _ = eF ≫ (H.map (I.plusSingleModelIso F).hom ≫
        H.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))) :=
      congrArg (fun f => eF ≫ f) hm
    _ = _ := (Category.assoc _ _ _).symm

/-- The augmentation into an injective resolution commutes with coefficient
transformations before passing from cycles to cohomology. -/
@[reassoc]
theorem toRightDerivedZero'_naturality
    {X : C} (I : InjectiveResolution X) :
    α.app X ≫ I.toRightDerivedZero' G =
      I.toRightDerivedZero' F ≫
        cyclesMap ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) 0 := by
  apply (cancel_mono (((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).iCycles 0)).1
  simp only [Category.assoc, cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
  exact (α.naturality (I.ι.f 0)).symm

/-- The actual augmentation readout in the integer-indexed resolution is natural
in the coefficient functor. -/
@[reassoc]
theorem actualSingleUnitReadout_naturality
    {X : C} (I : InjectiveResolution X) :
    α.app X ≫ I.actualSingleUnitReadout G =
      I.actualSingleUnitReadout F ≫
        homologyMap ((α.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) 0 := by
  apply (cancel_mono (I.coefficientExtendHomologyIso G 0).hom).1
  simp only [Category.assoc]
  rw [α.coefficientExtendHomologyIso_naturality I 0]
  simp only [InjectiveResolution.actualSingleUnitReadout, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  change α.app X ≫ I.toRightDerivedZero' G ≫
      ((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homologyπ 0 =
    I.toRightDerivedZero' F ≫
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homologyπ 0 ≫
        homologyMap ((α.mapHomologicalComplex (.up ℕ)).app I.cocomplex) 0
  rw [homologyπ_naturality, ← Category.assoc, ← α.toRightDerivedZero'_naturality I,
    Category.assoc]

/-- The bounded-derived single-object unit satisfies the actual coefficient
square, proved through its injective-resolution augmentation readout. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_naturality (X : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app X ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) =
      α.app X ≫ (G.rightDerivedFunctorPlusSingleUnit 0).app X := by
  let I := injectiveResolution X
  rw [← I.actualSingleUnitReadout_modelUnit F, ← I.actualSingleUnitReadout_modelUnit G,
    Category.assoc, ← α.plusSingleModelCohomologyIso_naturality I 0,
    ← Category.assoc, ← α.actualSingleUnitReadout_naturality I, Category.assoc]

/-- For left-exact functors the existing degree-zero single-object reader
commutes with the actual coefficient transformation. -/
@[reassoc]
theorem rightDerivedFunctorPlusZeroIso_naturality
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (X : C) :
    (DerivedCategory.Plus.homologyFunctor D 0).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
      G.rightDerivedFunctorPlusZeroIso.hom.app X =
    F.rightDerivedFunctorPlusZeroIso.hom.app X ≫ α.app X := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  letI := G.rightDerivedFunctorPlusSingleUnit_zero_isIso
  apply (cancel_epi ((F.rightDerivedFunctorPlusSingleUnit 0).app X)).1
  rw [← Category.assoc, α.rightDerivedFunctorPlusSingleUnit_naturality X, Category.assoc]
  have hF := congrArg (fun η => η.app X) F.rightDerivedFunctorPlusSingleUnit_comp_zeroIso
  have hG := congrArg (fun η => η.app X) G.rightDerivedFunctorPlusSingleUnit_comp_zeroIso
  have h₁ : α.app X ≫ (G.rightDerivedFunctorPlusSingleUnit 0).app X ≫
      G.rightDerivedFunctorPlusZeroIso.hom.app X = α.app X := by
    simpa only [NatTrans.comp_app, NatTrans.id_app, Category.comp_id] using
      congrArg (fun f => α.app X ≫ f) hG
  have h₂ : (F.rightDerivedFunctorPlusSingleUnit 0).app X ≫
      F.rightDerivedFunctorPlusZeroIso.hom.app X ≫ α.app X = α.app X := by
    simpa only [NatTrans.comp_app, NatTrans.id_app, Category.assoc, Category.id_comp] using
      congrArg (fun f => f ≫ α.app X) hF
  exact h₁.trans h₂.symm

end CategoryTheory.NatTrans
