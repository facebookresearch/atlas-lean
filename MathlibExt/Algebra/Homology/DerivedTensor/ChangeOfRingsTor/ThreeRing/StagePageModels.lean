/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.ModelNaturality

/-!
# The actual S-stage and T-stage page descriptions

The three-ring S coefficient operation is naturally the original S-tensor functor with
restricted T coefficient. Mapping that earned isomorphism gives an actual bicomplex and
total comparison, preserving input and coefficient maps. The native row-homology/projective
resolution calculation then gives its S-stage E2 Tor description.

The T-stage uses its own actual CE resolution and inner composite-scalar Tor. Its E2
calculation is earned separately. These two descriptions intentionally keep their different
intermediate modules and rings, while the already proved augmentation roofs identify the
ordinary R-Tor abutment. No page isomorphism across a nonflat intermediate scalar map is
asserted or supplied as input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The original S-stage coefficient bicomplex with the actual restricted T coefficient. -/
def restrictedStageBicomplex (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    HomologicalComplex₂ (ModuleCat.{u} R) (.down ℕ) (.down ℕ) :=
  (((coefficientTensor f ((ModuleCat.restrictScalars g).obj N)).mapHomologicalComplex (.down ℕ)).
    mapHomologicalComplex (.down ℕ)).obj (scalarCE f Q).bicomplex

/-- The actual coefficient functor comparison gives the S-stage bicomplex isomorphism. -/
def stageBicomplexRestrictionIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageBicomplex f g N Q ≅ restrictedStageBicomplex f g N Q where
  hom := mapBicomplexCoefficient (scalarCE f Q).bicomplex (stageCoefficientIso f g N).hom
  inv := mapBicomplexCoefficient (scalarCE f Q).bicomplex (stageCoefficientIso f g N).inv
  hom_inv_id := by
    rw [← mapBicomplexCoefficient_comp, (stageCoefficientIso f g N).hom_inv_id,
      mapBicomplexCoefficient_id]
  inv_hom_id := by
    rw [← mapBicomplexCoefficient_comp, (stageCoefficientIso f g N).inv_hom_id,
      mapBicomplexCoefficient_id]

/-- Native totalization maps the same actual S-stage bicomplex isomorphism. -/
def stageTotalRestrictionIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageTotal f g N Q ≅ (restrictedStageBicomplex f g N Q).total (.down ℕ) :=
  total.mapIso (stageBicomplexRestrictionIso f g N Q) (.down ℕ)

/-- The S-stage bicomplex comparison preserves every actual strict input comparison. -/
theorem stageBicomplexRestrictionIso_input_naturality
    {f : R →+* S} {g : S →+* T} {M M' : ModuleCat.{u} R} {k : M ⟶ M'}
    {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}
    (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) :
    (((stageCoefficient f g N).mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
        d.stageHom.bicomplexHom ≫ (stageBicomplexRestrictionIso f g N Q').hom =
      (stageBicomplexRestrictionIso f g N Q).hom ≫
        (((coefficientTensor f ((ModuleCat.restrictScalars g).obj N)).
          mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map d.stageHom.bicomplexHom :=
  (NatTrans.mapHomologicalComplex
    (NatTrans.mapHomologicalComplex (stageCoefficientIso f g N).hom (.down ℕ)) (.down ℕ)).
      naturality d.stageHom.bicomplexHom

/-- The actual S-stage comparison preserves arbitrary T-linear coefficient maps. -/
theorem stageBicomplexRestrictionIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    mapBicomplexCoefficient (scalarCE f Q).bicomplex (stageCoefficientMap f g h) ≫
        (stageBicomplexRestrictionIso f g N' Q).hom =
      (stageBicomplexRestrictionIso f g N Q).hom ≫
        mapBicomplexCoefficient (scalarCE f Q).bicomplex
          (coefficientTransformation f ((ModuleCat.restrictScalars g).map h)) := by
  simpa only [mapBicomplexCoefficient_comp] using
    congrArg (mapBicomplexCoefficient (scalarCE f Q).bicomplex)
      (stageCoefficientIso_coefficient_naturality f g h)

/-- The native S-stage spectral sequence of the actual three-ring coefficient model. -/
def stageSequence (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    SpectralSequence (ModuleCat.{u} R) (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1 :=
  (stageBicomplex f g N Q).partialTotalSpectralObject.spectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The native T-stage spectral sequence retains its different actual intermediate-ring data. -/
def targetSequence (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    SpectralSequence (ModuleCat.{u} R) (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1 :=
  (targetBicomplex f g N Q).partialTotalSpectralObject.spectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- Actual S-stage row resolutions compute E2 as S-Tor of the genuine inner S-valued Tor. -/
def stageSecondPageTorIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (p q : ℕ) :
    ((stageSequence f g N Q).page 2).X (p, q) ≅
      (outerCoefficientTor f ((ModuleCat.restrictScalars g).obj N) p).obj ((innerScalarTor f q).obj M) := by
  letI := scalarExtension_additive f
  let P := scalarCE f Q
  let H := stageCoefficient f g N
  exact (stageBicomplex f g N Q).partialTotalSecondPageVerticalHomologyIso p q ≪≫
    HomologicalComplex.homologyMapIso
      (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting H) p ≪≫
    ((P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj H p).symm ≪≫
    (stageCoefficientDerivedIso f g N p).app _ ≪≫
    (outerCoefficientTor f ((ModuleCat.restrictScalars g).obj N) p).mapIso
      ((Q.isoLeftDerivedObj (scalarExtension f) q).symm)

/-- Actual T-stage row resolutions separately compute E2 as T-Tor of the composite inner T-valued Tor. -/
def targetSecondPageTorIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (p q : ℕ) :
    ((targetSequence f g N Q).page 2).X (p, q) ≅
      (outerCoefficientTor (g.comp f) N p).obj ((innerScalarTor (g.comp f) q).obj M) := by
  letI := scalarExtension_additive (g.comp f)
  let P := scalarCE (g.comp f) Q
  let H := targetCoefficient f g N
  exact (targetBicomplex f g N Q).partialTotalSecondPageVerticalHomologyIso p q ≪≫
    HomologicalComplex.homologyMapIso
      (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting H) p ≪≫
    ((P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj H p).symm ≪≫
    (H.leftDerived p).mapIso ((Q.isoLeftDerivedObj (scalarExtension (g.comp f)) q).symm)

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
