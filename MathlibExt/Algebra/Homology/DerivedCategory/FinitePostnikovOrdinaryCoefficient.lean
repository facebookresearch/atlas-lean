/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovOrdinaryRightDerived
public import MathlibExt.Algebra.Homology.SpectralObjectPageMapNaturality

/-!
# Coefficient naturality of the Postnikov E₂ chart

An additive natural transformation acts on the finite Postnikov spectral
object. The ordinary E₂ chart identifies its page-two map with
`R^pα(H^q(X))`. In negative derived degrees the chart takes values in zero
objects. The same equations hold for cochain-complex representatives.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D ι ι' : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
  {c : ComplexShape ι} {c' : ComplexShape ι'}
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- The extension-by-zero comparison is natural in zero-preserving transformations. -/
@[reassoc]
theorem mapExtendIso_coefficient (α : F ⟶ G) (K : HomologicalComplex C c)
    (e : c.Embedding c') [e.IsRelIff] :
    (α.mapHomologicalComplex c').app (K.extend e) ≫ (G.mapExtendIso K e).hom =
      (F.mapExtendIso K e).hom ≫
        HomologicalComplex.extendMap ((α.mapHomologicalComplex c).app K) e := by
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    change α.app ((K.extend e).X (e.f i)) ≫ (G.mapExtendIso K e).hom.f (e.f i) =
      (F.mapExtendIso K e).hom.f (e.f i) ≫
        (HomologicalComplex.extendMap ((α.mapHomologicalComplex c).app K) e).f (e.f i)
    rw [F.mapExtendIso_hom_f, G.mapExtendIso_hom_f,
      HomologicalComplex.extendMap_f _ _ rfl]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun f => f ≫
        (((G.mapHomologicalComplex c).obj K).extendXIso e (i := i) rfl).inv)
        (α.naturality (K.extendXIso e (i := i) rfl).hom).symm
  · have h : ∀ i, e.f i ≠ j := fun i hi => hj ⟨i, hi⟩
    exact (((G.mapHomologicalComplex c).obj K).isZero_extend_X e j h).eq_of_tgt _ _

end CategoryTheory.Functor

namespace DerivedCategory.FinitePostnikov

open Category HomologicalComplex ComplexShape.Embedding ComposableArrows

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

@[reassoc]
private theorem singleZeroComputingIso_coefficient (α : F ⟶ G)
    (Y : C) (J : InjectiveResolution Y) :
    α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj Y) ≫
        (singleZeroComputingIso G Y J).hom =
      (singleZeroComputingIso F Y J).hom ≫
        DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app (extendedResolution J)) := by
  letI := injectiveModelUnit_isIso F (extendedResolution J)
  letI := injectiveModelUnit_isIso G (extendedResolution J)
  apply (cancel_mono (G.rightDerivedFunctorPlusUnit.app (extendedResolution J))).1
  simp only [singleZeroComputingIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← α.rightDerivedFunctorPlus_fac_app, Iso.inv_hom_id_assoc]
  exact (α.rightDerivedFunctorPlus.naturality (singleToResolutionIso Y J).hom).symm

@[reassoc]
private theorem singleZeroRightDerivedIso_coefficient (α : F ⟶ G)
    (Y : C) (J : InjectiveResolution Y) (p : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj Y)) ≫
        (singleZeroRightDerivedIso G Y J p).hom =
      (singleZeroRightDerivedIso F Y J p).hom ≫ (α.rightDerived p).app Y := by
  let K := extendedResolution J
  let H := DerivedCategory.Plus.homologyFunctor D (p : ℤ)
  have hA := congrArg H.map (singleZeroComputingIso_coefficient α Y J)
  simp only [Functor.map_comp] at hA
  have hB : H.map (DerivedCategory.Plus.Q.map (α.mapCochainComplexPlus.app K)) ≫
      (homologyFunctorFactors D (p : ℤ)).hom.app ((G.mapCochainComplexPlus.obj K).obj) =
    (homologyFunctorFactors D (p : ℤ)).hom.app ((F.mapCochainComplexPlus.obj K).obj) ≫
      (HomologicalComplex.homologyFunctor D (.up ℤ) (p : ℤ)).map
        ((α.mapHomologicalComplex (.up ℤ)).app (J.cocomplex.extend embeddingUpNat)) :=
    (homologyFunctorFactors D (p : ℤ)).hom.naturality
      ((α.mapHomologicalComplex (.up ℤ)).app (J.cocomplex.extend embeddingUpNat))
  have hC := congrArg ((HomologicalComplex.homologyFunctor D (.up ℤ) (p : ℤ)).map)
    (Functor.mapExtendIso_coefficient α J.cocomplex embeddingUpNat)
  simp only [Functor.map_comp] at hC
  have hD := HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := (α.mapHomologicalComplex (.up ℕ)).app J.cocomplex)
    embeddingUpNat (j := p) (j' := (p : ℤ)) rfl
  apply (cancel_mono (J.isoRightDerivedObj G p).hom).1
  rw [InjectiveResolution.rightDerived_app_eq α J p]
  simp only [singleZeroRightDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hA, reassoc_of% hB, reassoc_of% hC, hD]

/-- The shifted singleton chart is natural in the coefficient transformation. -/
@[reassoc]
theorem singleRightDerivedIso_coefficient (α : F ⟶ G) (Y : C) (p : ℕ) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q)).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C q).obj Y)) ≫
        (singleRightDerivedIso G Y p q).hom =
      (singleRightDerivedIso F Y p q).hom ≫ (α.rightDerived p).app Y := by
  let Z := (DerivedCategory.Plus.singleFunctor C 0).obj Y
  let s := ((DerivedCategory.Plus.singleFunctors C).shiftIso (-q) q 0 (by omega)).symm.app Y
  let eF := F.rightDerivedFunctorPlus.mapIso s ≪≫
    (F.rightDerivedFunctorPlus.commShiftIso (-q)).app Z
  let eG := G.rightDerivedFunctorPlus.mapIso s ≪≫
    (G.rightDerivedFunctorPlus.commShiftIso (-q)).app Z
  have hs : α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C q).obj Y) ≫
      eG.hom = eF.hom ≫
        (α.rightDerivedFunctorPlus.app Z)⟦-q⟧' := by
    have hc := NatTrans.congr_app
      (NatTrans.CommShift.shift_comm (τ := α.rightDerivedFunctorPlus) (-q)) Z
    simp only [whiskerLeft_app, whiskerRight_app] at hc
    simp only [eF, eG, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Category.assoc, ← α.rightDerivedFunctorPlus.naturality s.hom,
      Category.assoc, ← hc]
  have hA := congrArg ((DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q)).map) hs
  simp only [Functor.map_comp] at hA
  have hB := (((DerivedCategory.Plus.homologyFunctor D 0).shiftIso (-q)
    ((p : ℤ) + q) (p : ℤ) (by omega)).hom.naturality
      (α.rightDerivedFunctorPlus.app Z))
  simp only [singleRightDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hB,
    singleZeroRightDerivedIso_coefficient α Y (injectiveResolution Y) p]

/-- The right-derived coefficient transformation acts on finite Postnikov spectral objects. -/
def rightDerivedCoefficientMap (α : F ⟶ G) (X : DerivedCategory C) :
    (rightDerivedFunctor F).obj X ⟶ (rightDerivedFunctor G).obj X where
  hom := whiskerLeft ((spectralObjectFunctor (C := C)).obj X).ω₁ α.rightDerivedFunctorPlus
  comm f g := by
    let S := (spectralObjectFunctor (C := C)).obj X
    change (F.rightDerivedFunctorPlus.map (S.δ f g) ≫
        (F.rightDerivedFunctorPlus.commShiftIso (1 : ℤ)).hom.app (S.ω₁.obj (mk₁ f))) ≫
          (α.rightDerivedFunctorPlus.app (S.ω₁.obj (mk₁ f)))⟦(1 : ℤ)⟧' =
      α.rightDerivedFunctorPlus.app (S.ω₁.obj (mk₁ g)) ≫
        (G.rightDerivedFunctorPlus.map (S.δ f g) ≫
          (G.rightDerivedFunctorPlus.commShiftIso (1 : ℤ)).hom.app (S.ω₁.obj (mk₁ f)))
    have hc := NatTrans.congr_app
      (NatTrans.CommShift.shift_comm (τ := α.rightDerivedFunctorPlus) (1 : ℤ))
      (S.ω₁.obj (mk₁ f))
    simp only [whiskerLeft_app, whiskerRight_app] at hc
    rw [Category.assoc, hc, ← Category.assoc,
      α.rightDerivedFunctorPlus.naturality (S.δ f g), Category.assoc]

/-- Applying homology gives the coefficient map of the interval spectral objects. -/
def cohomologyCoefficientMap (α : F ⟶ G) (X : DerivedCategory C) :
    (cohomologyFunctor F).obj X ⟶ (cohomologyFunctor G).obj X :=
  (CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
    (DerivedCategory.Plus.homologyFunctor D 0) ℤ).map (rightDerivedCoefficientMap α X)

/-- The coefficient map on the page-two complexes. -/
def pageTwoCoefficientMap (α : F ⟶ G) (X : DerivedCategory C) :
    (spectralSequence F X).page 2 ⟶ (spectralSequence G X).page 2 :=
  (cohomologyCoefficientMap α X).spectralSequencePageMap
    CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt 2 (le_refl _)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The page-two map agrees with the interval-derived map in degree `p + q`. -/
@[reassoc]
theorem pageTwoIso_coefficient (α : F ⟶ G) (X : DerivedCategory C) (p q : ℤ) :
    (pageTwoCoefficientMap α X).f (p, q) ≫ (pageTwoIso G X (p, q)).hom =
      (pageTwoIso F X (p, q)).hom ≫
        (DerivedCategory.Plus.homologyFunctor D (p + q)).map
          (α.rightDerivedFunctorPlus.app ((intervalFunctor q (q + 1)).obj X)) := by
  let φ := cohomologyCoefficientMap α X
  have hP :=
    CategoryTheory.Abelian.SpectralObject.Hom.pageMapComponent_spectralSequenceFirstPageXIso_hom φ
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt (p, q)
      q (q + 1) rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl
  have hP' : (pageTwoCoefficientMap α X).f (p, q) ≫
      (((cohomologyFunctor G).obj X).spectralSequenceFirstPageXIso
        CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt (p, q)
        q (q + 1) rfl rfl (p + q) rfl).hom =
    (((cohomologyFunctor F).obj X).spectralSequenceFirstPageXIso
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt (p, q)
      q (q + 1) rfl rfl (p + q) rfl).hom ≫
        (φ.hom (p + q)).app (mk₁ (homOfLE (by omega : q ≤ q + 1))) := by
    simpa only [pageTwoCoefficientMap,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequencePageMap,
      CategoryTheory.Abelian.SpectralObject.Hom.pageMap] using hP
  have hI : (φ.hom (p + q)).app (mk₁ (homOfLE (by omega : q ≤ q + 1))) ≫
      (cohomologyIntervalIso G X q (q + 1) (by omega) (p + q)).hom =
    (cohomologyIntervalIso F X q (q + 1) (by omega) (p + q)).hom ≫
      (DerivedCategory.Plus.homologyFunctor D (p + q)).map
        (α.rightDerivedFunctorPlus.app ((intervalFunctor q (q + 1)).obj X)) := by
    let H := (DerivedCategory.Plus.homologyFunctor D 0).shift (p + q)
    change H.map (α.rightDerivedFunctorPlus.app
        (((spectralObjectFunctor (C := C)).obj X).ω₁.obj
          (mk₁ (homOfLE (by omega : q ≤ q + 1))))) ≫
        H.map (G.rightDerivedFunctorPlus.map (intervalIso X q (q + 1) (by omega)).hom) =
      H.map (F.rightDerivedFunctorPlus.map (intervalIso X q (q + 1) (by omega)).hom) ≫
        H.map (α.rightDerivedFunctorPlus.app ((intervalFunctor q (q + 1)).obj X))
    simpa only [Functor.map_comp] using congrArg H.map
      (α.rightDerivedFunctorPlus.naturality (intervalIso X q (q + 1) (by omega)).hom).symm
  simp only [pageTwoIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hP', hI]

/-- The ordinary E₂ chart is natural in additive coefficient transformations. -/
@[reassoc]
theorem pageTwoRightDerivedIso_coefficient (α : F ⟶ G)
    (X : DerivedCategory C) (p : ℕ) (q : ℤ) :
    (pageTwoCoefficientMap α X).f ((p : ℤ), q) ≫
        (pageTwoRightDerivedIso G X p q).hom =
      (pageTwoRightDerivedIso F X p q).hom ≫
        (α.rightDerived p).app ((homologyFunctor C q).obj X) := by
  have hP := pageTwoIso_coefficient α X (p : ℤ) q
  have hI := congrArg ((DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q)).map)
    (α.rightDerivedFunctorPlus.naturality (intervalIsoToSingle X q).hom).symm
  simp only [Functor.map_comp] at hI
  simp only [pageTwoRightDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hP, reassoc_of% hI,
    singleRightDerivedIso_coefficient α ((homologyFunctor C q).obj X) p q]

/-- The coefficient map in integer derived degrees, with zero values in negative degrees. -/
def rightDerivedIntCoefficient (α : F ⟶ G) (Y : C) (p : ℤ) :
    (if 0 ≤ p then (F.rightDerived p.toNat).obj Y else 0) ⟶
      (if 0 ≤ p then (G.rightDerived p.toNat).obj Y else 0) := by
  by_cases hp : 0 ≤ p
  · rw [if_pos hp]
    exact (α.rightDerived p.toNat).app Y
  · rw [if_neg hp]
    exact 0

/-- The ordinary E₂ coefficient square holds in every integer bidegree. -/
@[reassoc]
theorem pageTwoRightDerivedIntIso_coefficient (α : F ⟶ G)
    (X : DerivedCategory C) (p q : ℤ) :
    (pageTwoCoefficientMap α X).f (p, q) ≫ (pageTwoRightDerivedIntIso G X p q).hom =
      (pageTwoRightDerivedIntIso F X p q).hom ≫
        rightDerivedIntCoefficient α ((homologyFunctor C q).obj X) p := by
  cases p with
  | ofNat p =>
      simpa [pageTwoRightDerivedIntIso, rightDerivedIntCoefficient] using
        pageTwoRightDerivedIso_coefficient α X p q
  | negSucc p =>
      exact (isZero_pageTwo_of_negative F X (Int.negSucc p) q (by omega)).eq_of_src _ _

/-- The cochain E₂ chart is natural in coefficient transformations. -/
@[reassoc]
theorem pageTwoRightDerivedComplexIso_coefficient (α : F ⟶ G)
    (A : CochainComplex C ℤ) (p : ℕ) (q : ℤ) :
    (pageTwoCoefficientMap α (DerivedCategory.Q.obj A)).f ((p : ℤ), q) ≫
        (pageTwoRightDerivedComplexIso G A p q).hom =
      (pageTwoRightDerivedComplexIso F A p q).hom ≫ (α.rightDerived p).app (A.homology q) := by
  simp only [pageTwoRightDerivedComplexIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% pageTwoRightDerivedIso_coefficient α (DerivedCategory.Q.obj A) p q,
    ← (α.rightDerived p).naturality ((homologyFunctorFactors C q).app A).hom]

end DerivedCategory.FinitePostnikov
