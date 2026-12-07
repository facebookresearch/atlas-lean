/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ConvergenceAndEdges
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.MappedAugmentationCoefficient
public import MathlibExt.Algebra.Homology.PartialTotalSecondPageNaturality

/-!
# Actual coefficient naturality of change-of-rings Tor pages and edges

An S-linear coefficient map N→N' gives its actual tensor transformation, then a map of
the same CE coefficient bicomplex. Existing page-map and split-homology naturality compute
the E₂ coefficient square. The actual second differential and finite-filtration edge maps
are transported from that same bicomplex map. No E₂ compatibility equation is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual CE bicomplex map induced by an S-linear coefficient map. -/
def coefficientBicomplexMap (f : R →+* S) {N N' : ModuleCat.{u} S}
    (g : N ⟶ N') (M : ModuleCat.{u} R) :
    coefficientBicomplex f N M ⟶ coefficientBicomplex f N' M :=
  mapBicomplexCoefficient (cartanEilenbergModel f M).bicomplex (coefficientTransformation f g)

/-- The native spectral-sequence map on the actual CE coefficient bicomplex. -/
def coefficientSequenceMap (f : R →+* S) {N N' : ModuleCat.{u} S}
    (g : N ⟶ N') (M : ModuleCat.{u} R) :
    spectralSequence f N M ⟶ spectralSequence f N' M :=
  partialTotalSpectralSequenceMap (coefficientBicomplexMap f g M)

/-- The existing E₂ chart is natural on the actual coefficient bicomplex map. -/
theorem secondPageChart_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (p q : ℕ) :
    ((coefficientSequenceMap f g M).hom 2).f (p, q) ≫
        ((coefficientBicomplex f N' M).partialTotalSecondPageVerticalHomologyIso p q).hom =
      ((coefficientBicomplex f N M).partialTotalSecondPageVerticalHomologyIso p q).hom ≫
        HomologicalComplex.homologyMap
          (verticalHomologyComplexMap (coefficientBicomplexMap f g M) q) p :=
  partialTotalSecondPageVerticalHomologyIso_naturality (coefficientBicomplexMap f g M) p q

/-- The actual split-row homology comparison preserves coefficient transformation. -/
theorem splitRow_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (q : ℕ) :
    mappedVerticalHomologyCoefficientMap (cartanEilenbergModel f M).bicomplex
        (coefficientTransformation f g) q ≫
      (verticalHomologyComplexMapFunctorIso (cartanEilenbergModel f M).bicomplex q
        (cartanEilenbergModel f M).rowComplexSplitting (coefficientTensor f N')).hom =
    (verticalHomologyComplexMapFunctorIso (cartanEilenbergModel f M).bicomplex q
      (cartanEilenbergModel f M).rowComplexSplitting (coefficientTensor f N)).hom ≫
      (NatTrans.mapHomologicalComplex (coefficientTransformation f g) (ComplexShape.down ℕ)).app
        ((cartanEilenbergModel f M).bicomplex.verticalHomologyComplex q) :=
  verticalHomologyComplexMapFunctorIso_coefficient_naturality
    (cartanEilenbergModel f M).bicomplex q (cartanEilenbergModel f M).rowComplexSplitting
    (coefficientTransformation f g)

/-- The complete E₂ derived chart is natural for an actual coefficient module map.
The proof composes the actual page chart, split-row homology, resolution and inner-Tor
squares. In particular no desired E₂ coefficient compatibility is a hypothesis. -/
theorem secondPageDerivedIso_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (p q : ℕ) :
    ((coefficientSequenceMap f g M).hom 2).f (p, q) ≫
        (secondPageDerivedIso f N' M p q).hom =
      (secondPageDerivedIso f N M p q).hom ≫
        (NatTrans.leftDerived (coefficientTransformation f g) p).app
          ((innerScalarTor f q).obj M) := by
  letI := scalarExtension_additive f
  let P := cartanEilenbergModel f M
  let Q := P.cartanEilenbergVerticalHomologyResolution q
  let τ := coefficientTransformation f g
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) p
  let a := (coefficientBicomplex f N M).partialTotalSecondPageVerticalHomologyIso p q
  let a' := (coefficientBicomplex f N' M).partialTotalSecondPageVerticalHomologyIso p q
  let b := T.mapIso
    (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting
      (coefficientTensor f N))
  let b' := T.mapIso
    (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting
      (coefficientTensor f N'))
  let c := (Q.isoLeftDerivedObj (coefficientTensor f N) p).symm
  let c' := (Q.isoLeftDerivedObj (coefficientTensor f N') p).symm
  let v := ((projectiveResolution M).isoLeftDerivedObj (scalarExtension f) q).inv
  let d := ((coefficientTensor f N).leftDerived p).map v
  let d' := ((coefficientTensor f N').leftDerived p).map v
  let k₀ := ((coefficientSequenceMap f g M).hom 2).f (p, q)
  let k₁ := T.map (verticalHomologyComplexMap (coefficientBicomplexMap f g M) q)
  let k₂ := T.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.down ℕ)).app Q.complex)
  let k₃ := (NatTrans.leftDerived τ p).app ((extendedResolution f M).homology q)
  let k₄ := (NatTrans.leftDerived τ p).app ((innerScalarTor f q).obj M)
  have ha : k₀ ≫ a'.hom = a.hom ≫ k₁ := by
    exact secondPageChart_coefficient_naturality f g M p q
  have hb : k₁ ≫ b'.hom = b.hom ≫ k₂ := by
    have h := congrArg T.map (splitRow_coefficient_naturality f g M q)
    simpa only [Functor.map_comp] using h
  have hc : k₂ ≫ c'.hom = c.hom ≫ k₃ := by
    exact Q.isoLeftDerivedObj_inv_naturality_functor τ p
  have hd : k₃ ≫ d' = d ≫ k₄ := by
    exact (NatTrans.leftDerived τ p).naturality v
  have sa : CommSq a.hom k₀ k₁ a'.hom := ⟨ha.symm⟩
  have sb : CommSq b.hom k₁ k₂ b'.hom := ⟨hb.symm⟩
  have sc : CommSq c.hom k₂ k₃ c'.hom := ⟨hc.symm⟩
  have sd : CommSq d k₃ k₄ d' := ⟨hd.symm⟩
  change k₀ ≫ (a'.hom ≫ b'.hom ≫ c'.hom ≫ d') =
    (a.hom ≫ b.hom ≫ c.hom ≫ d) ≫ k₄
  exact (sa.horiz_comp (sb.horiz_comp (sc.horiz_comp sd))).w.symm

/-- The E₂ identification with ordinary restricted S-Tor preserves actual coefficient maps. -/
theorem secondPageTorIso_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (p q : ℕ) :
    ((coefficientSequenceMap f g M).hom 2).f (p, q) ≫
        (secondPageTorIso f N' M p q).hom =
      (secondPageTorIso f N M p q).hom ≫
        (ModuleCat.restrictScalars f).map
          ((NatTrans.leftDerived ((curriedTensor (ModuleCat.{u} S)).map g) p).app
            ((innerScalarTor f q).obj M)) := by
  have ha := secondPageDerivedIso_coefficient_naturality f g M p q
  have hb := congrArg (fun τ => τ.app ((innerScalarTor f q).obj M))
    (outerTorRestrictionIso_naturality_coefficient f g p)
  change _ ≫ ((secondPageDerivedIso f N' M p q).hom ≫
      (outerTorRestrictionIso f N' p).hom.app _) =
    ((secondPageDerivedIso f N M p q).hom ≫
      (outerTorRestrictionIso f N p).hom.app _) ≫ _
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc]

/-- The actual coefficient map on the ordinary R-Tor abutment. -/
def abutmentCoefficientMap (f : R →+* S) {N N' : ModuleCat.{u} S}
    (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) :
    abutment f N M n ⟶ abutment f N' M n :=
  (NatTrans.leftDerived ((curriedTensor (ModuleCat.{u} R)).map
    ((ModuleCat.restrictScalars f).map g)) n).app M

/-- The earned total comparison to ordinary R-Tor preserves actual coefficient maps.
The augmentation square is proved on the original CE map, and the remaining squares
are the native composite-complex and projective-resolution comparisons. -/
theorem totalHomologyTorIso_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) :
    HomologicalComplex.homologyMap (total.map (coefficientBicomplexMap f g M) (.down ℕ)) n ≫
        (totalHomologyTorIso f N' M n).hom =
      (totalHomologyTorIso f N M n).hom ≫ abutmentCoefficientMap f g M n := by
  letI := scalarExtension_additive f
  letI := totalAugmentation_quasiIso f N M
  letI := totalAugmentation_quasiIso f N' M
  let P := cartanEilenbergModel f M
  let Q := projectiveResolution M
  let τ := coefficientTransformation f g
  let γ := whiskerLeft (scalarExtension f) τ
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℕ) n
  let a := asIso (T.map (P.mappedTotalAugmentation (coefficientTensor f N)))
  let a' := asIso (T.map (P.mappedTotalAugmentation (coefficientTensor f N')))
  let χ := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension f ⋙ coefficientTensor f N)) (.down ℕ)
  let χ' := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension f ⋙ coefficientTensor f N')) (.down ℕ)
  let b := T.mapIso ((χ.app Q.complex).symm)
  let b' := T.mapIso ((χ'.app Q.complex).symm)
  let c := (Q.isoLeftDerivedObj (scalarExtension f ⋙ coefficientTensor f N) n).symm
  let c' := (Q.isoLeftDerivedObj (scalarExtension f ⋙ coefficientTensor f N') n).symm
  let d := (compositeOrdinaryTorIso f N n).app M
  let d' := (compositeOrdinaryTorIso f N' n).app M
  let k₀ := T.map (total.map (coefficientBicomplexMap f g M) (.down ℕ))
  let k₁ := T.map ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app (extendedResolution f M))
  let k₂ := T.map ((NatTrans.mapHomologicalComplex γ (.down ℕ)).app Q.complex)
  let k₃ := (NatTrans.leftDerived γ n).app M
  let k₄ := abutmentCoefficientMap f g M n
  have ha : k₀ ≫ a'.hom = a.hom ≫ k₁ := by
    have h := congrArg T.map (P.mappedTotalAugmentation_coefficient_naturality τ)
    simpa only [Functor.map_comp] using h
  have hχ : (NatTrans.mapHomologicalComplex τ (.down ℕ)).app (extendedResolution f M) ≫
      (χ'.app Q.complex).inv =
      (χ.app Q.complex).inv ≫ (NatTrans.mapHomologicalComplex γ (.down ℕ)).app Q.complex := by
    apply HomologicalComplex.hom_ext
    intro i
    change τ.app ((scalarExtension f).obj (Q.complex.X i)) ≫ 𝟙 _ =
      𝟙 _ ≫ τ.app ((scalarExtension f).obj (Q.complex.X i))
    simp only [Category.comp_id, Category.id_comp]
  have hb : k₁ ≫ b'.hom = b.hom ≫ k₂ := by
    simpa only [Functor.map_comp] using congrArg T.map hχ
  have hc : k₂ ≫ c'.hom = c.hom ≫ k₃ :=
    Q.isoLeftDerivedObj_inv_naturality_functor γ n
  have hd : k₃ ≫ d'.hom = d.hom ≫ k₄ := by
    exact congrArg (fun α => α.app M) (compositeOrdinaryTorIso_coefficient_naturality f g n)
  have sa : CommSq a.hom k₀ k₁ a'.hom := ⟨ha.symm⟩
  have sb : CommSq b.hom k₁ k₂ b'.hom := ⟨hb.symm⟩
  have sc : CommSq c.hom k₂ k₃ c'.hom := ⟨hc.symm⟩
  have sd : CommSq d.hom k₃ k₄ d'.hom := ⟨hd.symm⟩
  change k₀ ≫ (a'.hom ≫ b'.hom ≫ c'.hom ≫ d'.hom) =
    (a.hom ≫ b.hom ≫ c.hom ≫ d.hom) ≫ k₄
  exact (sa.horiz_comp (sb.horiz_comp (sc.horiz_comp sd))).w.symm

/-- The actual spectral endpoint comparison preserves the ordinary R-Tor coefficient map. -/
theorem endpointTorIso_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) :
    partialTotalEndpointMap (coefficientBicomplexMap f g M) n ≫
        (endpointTorIso f N' M n).hom =
      (endpointTorIso f N M n).hom ≫ abutmentCoefficientMap f g M n := by
  have ha := partialTotalSpectralAbutmentHomologyIso_naturality (coefficientBicomplexMap f g M) n
  have hb := totalHomologyTorIso_coefficient_naturality f g M n
  change _ ≫ ((coefficientBicomplex f N' M).partialTotalSpectralAbutmentHomologyIso n).hom ≫
      (totalHomologyTorIso f N' M n).hom =
    (((coefficientBicomplex f N M).partialTotalSpectralAbutmentHomologyIso n).hom ≫
      (totalHomologyTorIso f N M n).hom) ≫ _
  rw [ha, Category.assoc, hb, ← Category.assoc]

/-- The actual page-two transgression preserves the coefficient map of that same sequence. -/
theorem pageTwoDifferential_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    ((coefficientSequenceMap f g M).hom 2).f (2, 0) ≫
        ((spectralSequence f N' M).page 2).d (2, 0) (0, 1) =
      ((spectralSequence f N M).page 2).d (2, 0) (0, 1) ≫
        ((coefficientSequenceMap f g M).hom 2).f (0, 1) :=
  ((coefficientSequenceMap f g M).hom 2).comm (2, 0) (0, 1)

/-- The actual degree-two edge preserves its coefficient endpoint and page map. -/
theorem edgeTwo_native_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    partialTotalEndpointMap (coefficientBicomplexMap f g M) 2 ≫
        (coefficientBicomplex f N' M).partialTotalFiveTermFirst =
      (coefficientBicomplex f N M).partialTotalFiveTermFirst ≫
        ((coefficientSequenceMap f g M).hom 2).f (2, 0) :=
  partialTotalFiveTermFirst_naturality (coefficientBicomplexMap f g M)

/-- The actual degree-one incoming edge preserves coefficient maps, with no extra edge data. -/
theorem edgeOneIn_native_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    ((coefficientSequenceMap f g M).hom 2).f (0, 1) ≫
        (coefficientBicomplex f N' M).partialTotalFiveTermThird =
      (coefficientBicomplex f N M).partialTotalFiveTermThird ≫
        partialTotalEndpointMap (coefficientBicomplexMap f g M) 1 :=
  partialTotalFiveTermThird_naturality (coefficientBicomplexMap f g M)

/-- The actual degree-one outgoing edge is natural on the same coefficient bicomplex maps. -/
theorem edgeOneOut_native_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    partialTotalEndpointMap (coefficientBicomplexMap f g M) 1 ≫
        (coefficientBicomplex f N' M).partialTotalFiveTermLast =
      (coefficientBicomplex f N M).partialTotalFiveTermLast ≫
        ((coefficientSequenceMap f g M).hom 2).f (1, 0) :=
  partialTotalFiveTermLast_naturality (coefficientBicomplexMap f g M)

end ModuleCat.DerivedTensor.ChangeOfRingsTor
