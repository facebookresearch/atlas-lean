/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ModuleEdges

/-!
# Canonical module-input functoriality beginning at E₂

The actual strict projective and CE lifts are noncanonical. Their E₂ maps are nevertheless
the actual ordinary derived-functor input maps. Native successor-homology transitions
therefore make every retained page beginning at E₂ independent of those choices.

Identity and composition of the same actual retained spectral maps follow from the
ordinary inner and outer Tor functor laws. This constructs the module-input spectral
functor without imposing strict functoriality on the chosen CE lifts. Its E₂ family and
actual total-homology family have their earned natural comparisons to the ordinary
inner/outer Tor and R-Tor input functors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual change-of-rings sequence with its native pages retained from E₂ onward. -/
def torSequenceFromTwo (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    SpectralSequence (ModuleCat.{u} R) (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 2 :=
  SpectralSequence.fromPage (spectralSequence f N M) 2 (by decide)

/-- Any two actual comparisons over one module map induce identical retained spectral maps.
The proof uses their earned E₂ calculation and the native later-page determination theorem. -/
theorem moduleSequenceFromTwoMap_comparison_independent
    {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}
    (d e : ModuleComparison f g) (N : ModuleCat.{u} S) :
    moduleSequenceFromTwoMap d N = moduleSequenceFromTwoMap e N := by
  apply SpectralSequence.hom_ext_of_start
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  apply (cancel_mono (secondPageDerivedIso f N M' p q).hom).1
  exact (secondPageDerivedIso_module_naturality d N p q).trans
    (secondPageDerivedIso_module_naturality e N p q).symm

/-- The actual total-homology input map is independent of the projective and CE comparison choices. -/
theorem moduleTotalHomologyMap_comparison_independent
    {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}
    (d e : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) :
    HomologicalComplex.homologyMap (moduleTotalMap d N) n =
      HomologicalComplex.homologyMap (moduleTotalMap e N) n := by
  apply (cancel_mono (totalHomologyTorIso f N M' n).hom).1
  exact (totalHomologyTorIso_module_naturality d N n).trans
    (totalHomologyTorIso_module_naturality e N n).symm

/-- The actual endpoint input map is independent of the same genuine comparison choices. -/
theorem moduleEndpointMap_comparison_independent
    {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}
    (d e : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) :
    moduleEndpointMap d N n = moduleEndpointMap e N n := by
  apply (cancel_mono (endpointTorIso f N M' n).hom).1
  exact (endpointTorIso_module_naturality d N n).trans
    (endpointTorIso_module_naturality e N n).symm

/-- Choose real native projective/CE lifts and retain the resulting actual spectral map from E₂. -/
def moduleInputSequenceMap (f : R →+* S) (N : ModuleCat.{u} S)
    {M M' : ModuleCat.{u} R} (g : M ⟶ M') :
    torSequenceFromTwo f N M ⟶ torSequenceFromTwo f N M' :=
  moduleSequenceFromTwoMap (ModuleComparison.choose f g) N

/-- The actual change-of-rings sequence is a module-input functor from E₂ onward.
Its laws are earned from the ordinary Tor maps and the native successor-homology transitions. -/
def moduleSequenceFunctor (f : R →+* S) (N : ModuleCat.{u} S) :
    ModuleCat.{u} R ⥤
      SpectralSequence (ModuleCat.{u} R) (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 2 where
  obj M := torSequenceFromTwo f N M
  map g := moduleInputSequenceMap f N g
  map_id M := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono (secondPageDerivedIso f N M p q).hom).1
    change ((moduleSequenceMap (ModuleComparison.choose f (𝟙 M)) N).hom 2).f (p, q) ≫ _ = 𝟙 _ ≫ _
    rw [secondPageDerivedIso_module_naturality, Functor.map_id, Functor.map_id,
      Category.comp_id, Category.id_comp]
  map_comp g h := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono (secondPageDerivedIso f N _ p q).hom).1
    change ((moduleSequenceMap (ModuleComparison.choose f (g ≫ h)) N).hom 2).f (p, q) ≫ _ =
      (((moduleSequenceMap (ModuleComparison.choose f g) N).hom 2).f (p, q) ≫
        ((moduleSequenceMap (ModuleComparison.choose f h) N).hom 2).f (p, q)) ≫ _
    rw [secondPageDerivedIso_module_naturality, Category.assoc,
      secondPageDerivedIso_module_naturality, ← Category.assoc,
      secondPageDerivedIso_module_naturality, Category.assoc,
      Functor.map_comp, Functor.map_comp]

/-- The actual E₂ input maps form the bidegree-(p,q) module-input family. -/
def secondPageInputFamily (f : R →+* S) (N : ModuleCat.{u} S) (p q : ℕ) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ((spectralSequence f N M).page 2).X (p, q)
  map g := ((moduleInputSequenceMap f N g).hom 2).f (p, q)
  map_id M := by
    exact congrArg (fun φ => (φ.hom 2).f (p, q)) ((moduleSequenceFunctor f N).map_id M)
  map_comp g h := by
    exact congrArg (fun φ => (φ.hom 2).f (p, q)) ((moduleSequenceFunctor f N).map_comp g h)

/-- The actual E₂ input family naturally computes outer Tor of the genuine inner S-module Tor. -/
def secondPageInputNatIso (f : R →+* S) (N : ModuleCat.{u} S) (p q : ℕ) :
    secondPageInputFamily f N p q ≅ innerScalarTor f q ⋙ outerCoefficientTor f N p :=
  NatIso.ofComponents (fun M => secondPageDerivedIso f N M p q)
    (fun {M M'} g => secondPageDerivedIso_module_naturality (ModuleComparison.choose f g) N p q)

/-- The actual total homology with chosen real module comparisons is an input functor. -/
def totalHomologyInputFamily (f : R →+* S) (N : ModuleCat.{u} S) (n : ℕ) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ((coefficientBicomplex f N M).total (.down ℕ)).homology n
  map g := HomologicalComplex.homologyMap (moduleTotalMap (ModuleComparison.choose f g) N) n
  map_id M := by
    apply (cancel_mono (totalHomologyTorIso f N M n).hom).1
    rw [totalHomologyTorIso_module_naturality]
    simp only [moduleTorMap, Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp g h := by
    apply (cancel_mono (totalHomologyTorIso f N _ n).hom).1
    rw [totalHomologyTorIso_module_naturality, Category.assoc,
      totalHomologyTorIso_module_naturality, ← Category.assoc,
      totalHomologyTorIso_module_naturality, Category.assoc]
    simp only [moduleTorMap, Functor.map_comp, Category.assoc]

/-- The actual total-homology input family naturally computes ordinary R-Tor of restricted N. -/
def totalHomologyInputTorNatIso (f : R →+* S) (N : ModuleCat.{u} S) (n : ℕ) :
    totalHomologyInputFamily f N n ≅
      (((curriedTensor (ModuleCat.{u} R)).obj ((ModuleCat.restrictScalars f).obj N)).leftDerived n) :=
  NatIso.ofComponents (fun M => totalHomologyTorIso f N M n)
    (fun {M M'} g => totalHomologyTorIso_module_naturality (ModuleComparison.choose f g) N n)

end ModuleCat.DerivedTensor.ChangeOfRingsTor
