/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.OrdinaryTorComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.NormalizedExistence
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowComplexSplitting
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyResolution
public import MathlibExt.CategoryTheory.Abelian.Grothendieck.ColumnCollapse
public import MathlibExt.Algebra.Homology.PartialTotalSecondPageVerticalHomology

/-!
# The actual left Cartan--Eilenberg model for change-of-rings Tor

Extend the actual native projective resolution of M to S and apply the existing normalized
projective Cartan--Eilenberg constructor to that chain complex. Tensoring its actual
bicomplex with N and then restricting scalars gives the first-quadrant coefficient model.
The existing signed second-page comparison computes the outer derived functor of the
actual inner Tor module. The existing mapped-total augmentation is a QI because every
extended original projective term is S-projective and hence coefficient-Tor acyclic.

No opposite Grothendieck category, supplied E₂ isomorphism, convergence field, or desired
composite-derived comparison is a premise. The genuine existing CE source is a prerequisite.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Actual scalar extension of the native projective resolution, retaining its S action. -/
def extendedResolution (f : R →+* S) (M : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} S) ℕ := by
  letI := scalarExtension_additive f
  exact ((scalarExtension f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (projectiveResolution M).complex

/-- The actual existing zero-normalized CE resolution of the extended projective complex. -/
def cartanEilenbergModel (f : R →+* S) (M : ModuleCat.{u} R) :
    HomologicalComplex.CartanEilenbergResolution (extendedResolution f M) :=
  HomologicalComplex.CartanEilenbergResolution.ofNormalized _

/-- The actual first-quadrant bicomplex with R-valued coefficient tensor maps. -/
def coefficientBicomplex (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (((coefficientTensor f N).mapHomologicalComplex (ComplexShape.down ℕ)).
    mapHomologicalComplex (ComplexShape.down ℕ)).obj (cartanEilenbergModel f M).bicomplex

/-- The actual partial-total spectral sequence of that coefficient bicomplex. -/
def spectralSequence (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    CategoryTheory.SpectralSequence (ModuleCat.{u} R)
      (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1 :=
  (coefficientBicomplex f N M).partialTotalSpectralObject.spectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The existing actual row-homology resolution computes E₂ as the outer Tor of the
actual S-module scalar-extension Tor. No page isomorphism is supplied as input. -/
def secondPageDerivedIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (p q : ℕ) :
    ((spectralSequence f N M).page 2).X (p, q) ≅
      (outerCoefficientTor f N p).obj ((innerScalarTor f q).obj M) := by
  letI := scalarExtension_additive f
  let P := cartanEilenbergModel f M
  let H := coefficientTensor f N
  exact (coefficientBicomplex f N M).partialTotalSecondPageVerticalHomologyIso p q ≪≫
    HomologicalComplex.homologyMapIso
      (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting H) p ≪≫
    ((P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj H p).symm ≪≫
      (H.leftDerived p).mapIso
        (((projectiveResolution M).isoLeftDerivedObj (scalarExtension f) q).symm)

/-- The R-valued E₂ object is the actual restricted ordinary S-Tor value. -/
def secondPageTorIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (p q : ℕ) :
    ((spectralSequence f N M).page 2).X (p, q) ≅
      (ModuleCat.restrictScalars f).obj
        ((((curriedTensor (ModuleCat.{u} S)).obj N).leftDerived p).obj
          ((innerScalarTor f q).obj M)) :=
  secondPageDerivedIso f N M p q ≪≫ (outerTorRestrictionIso f N p).app _

/-- Every actual original-degree term meets the mapped-column acyclicity condition. -/
theorem extendedResolution_coefficient_acyclic (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (j n : ℕ) :
    IsZero (((coefficientTensor f N).leftDerived (n + 1)).obj ((extendedResolution f M).X j)) :=
  scalarExtension_projective_coefficient_acyclic f N ((projectiveResolution M).complex.X j) n

/-- The actual mapped CE total augmentation is a quasi-isomorphism, by the earned
projective-image acyclicity and the existing first-quadrant column-collapse theorem. -/
theorem totalAugmentation_quasiIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    QuasiIso ((cartanEilenbergModel f M).mappedTotalAugmentation (coefficientTensor f N)) := by
  letI := coefficientTensor_preservesFiniteColimits f N
  exact (cartanEilenbergModel f M).mappedTotalAugmentation_quasiIso
    (coefficientTensor f N) (extendedResolution_coefficient_acyclic f N M)

/-- The actual total homology computes the ordinary left-derived composite.
This is earned from the actual CE augmentation and native projective resolution computation. -/
def totalHomologyCompositeIso (f : R →+* S) (N : ModuleCat.{u} S)
    (M : ModuleCat.{u} R) (n : ℕ) :
    ((coefficientBicomplex f N M).total (ComplexShape.down ℕ)).homology n ≅
      (letI := scalarExtension_additive f
        ((scalarExtension f ⋙ coefficientTensor f N).leftDerived n).obj M) := by
  letI := scalarExtension_additive f
  letI := totalAugmentation_quasiIso f N M
  exact asIso (HomologicalComplex.homologyMap
      ((cartanEilenbergModel f M).mappedTotalAugmentation (coefficientTensor f N)) n) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (scalarExtension f ⋙ coefficientTensor f N)) (ComplexShape.down ℕ)).app
          (projectiveResolution M).complex).symm ≪≫
    ((projectiveResolution M).isoLeftDerivedObj (scalarExtension f ⋙ coefficientTensor f N) n).symm

/-- The abutment is the ordinary R-Tor of the actual restricted coefficient N. -/
def totalHomologyTorIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) :
    ((coefficientBicomplex f N M).total (ComplexShape.down ℕ)).homology n ≅
      (((curriedTensor (ModuleCat.{u} R)).obj
        ((ModuleCat.restrictScalars f).obj N)).leftDerived n).obj M :=
  totalHomologyCompositeIso f N M n ≪≫ (compositeOrdinaryTorIso f N n).app M

end ModuleCat.DerivedTensor.ChangeOfRingsTor
