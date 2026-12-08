/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CoefficientNaturality

/-!
# A finite filtration of the actual ordinary Tor abutment

The image of each original partial-total stage is transported into ordinary Tor by the
earned endpoint comparison. These are actual subobjects of Tor, with the maps between
stages obtained from the existing spectral endpoint image maps. Negative stages vanish
and stage n is all Torₙ. Existing first-quadrant stabilization identifies every sufficiently
late E_(p,q) with the successive quotient at stages p−1 and p of this actual Tor filtration.
The same coefficient map preserves the Tor filtration and the maps between its stages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The original partial-total stage map followed by the earned ordinary Tor comparison. -/
def torStageMap (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (n : ℕ) (i : EInt) :
    (coefficientBicomplex f N M).partialTotalSpectralObject.stableIntervalStep (-(n : ℤ)) i ⟶
      abutment f N M n :=
  (coefficientBicomplex f N M).partialTotalSpectralObject.stableIntervalStepToAbutment
    (-(n : ℤ)) i ≫ (endpointTorIso f N M n).hom

/-- The actual image subobject of ordinary Tor contributed by a partial-total stage. -/
abbrev torFiltration (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (n : ℕ) (i : EInt) : ModuleCat.{u} R :=
  image (torStageMap f N M n i)

/-- The actual inclusion of a filtration stage into ordinary Tor. -/
abbrev torFiltrationι (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (n : ℕ) (i : EInt) : torFiltration f N M n i ⟶ abutment f N M n :=
  image.ι (torStageMap f N M n i)

/-- Applying the native image functor to the actual endpoint isomorphism transports
an old endpoint image to its image in ordinary Tor. -/
def torFiltrationImageIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (n : ℕ) (i : EInt) :
    image ((coefficientBicomplex f N M).partialTotalSpectralObject.
      stableIntervalStepToAbutment (-(n : ℤ)) i) ≅ torFiltration f N M n i :=
  (im (ModuleCat.{u} R)).mapIso
    (Arrow.isoMk (Iso.refl _) (endpointTorIso f N M n)
      (by simp only [torStageMap, Iso.refl_hom, Category.id_comp]))

/-- The transported image isomorphism preserves its actual Tor inclusion. -/
@[reassoc]
theorem torFiltrationImageIso_hom_ι (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) (i : EInt) :
    (torFiltrationImageIso f N M n i).hom ≫ torFiltrationι f N M n i =
      image.ι ((coefficientBicomplex f N M).partialTotalSpectralObject.
        stableIntervalStepToAbutment (-(n : ℤ)) i) ≫ (endpointTorIso f N M n).hom :=
  image.map_ι _

private theorem torFiltrationImageIso_inv_inclusion (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) (i : EInt) :
    (torFiltrationImageIso f N M n i).inv ≫
        image.ι ((coefficientBicomplex f N M).partialTotalSpectralObject.
          stableIntervalStepToAbutment (-(n : ℤ)) i) ≫ (endpointTorIso f N M n).hom =
      torFiltrationι f N M n i := by
  rw [← torFiltrationImageIso_hom_ι, Iso.inv_hom_id_assoc]

/-- The existing endpoint image map gives the actual inclusion between Tor stages. -/
def torFiltrationMap (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    torFiltration f N M n i ⟶ torFiltration f N M n j :=
  (torFiltrationImageIso f N M n i).inv ≫
    (coefficientBicomplex f N M).partialTotalSpectralObject.stableIntervalImageMap (-(n : ℤ)) hij ≫
      (torFiltrationImageIso f N M n j).hom

/-- The actual stage map preserves the inclusion in ordinary Tor. -/
@[reassoc]
theorem torFiltrationMap_ι (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    torFiltrationMap f N M n hij ≫ torFiltrationι f N M n j = torFiltrationι f N M n i := by
  let X := (coefficientBicomplex f N M).partialTotalSpectralObject
  let φ := X.stableIntervalImageMap (-(n : ℤ)) hij
  let i' := image.ι (X.stableIntervalStepToAbutment (-(n : ℤ)) j)
  let e := endpointTorIso f N M n
  simp only [torFiltrationMap, Category.assoc]
  rw [torFiltrationImageIso_hom_ι]
  have hφ : φ ≫ i' = image.ι (X.stableIntervalStepToAbutment (-(n : ℤ)) i) :=
    X.stableIntervalImageMap_comp_ι (-(n : ℤ)) hij
  change (torFiltrationImageIso f N M n i).inv ≫ φ ≫ i' ≫ e.hom = _
  rw [← Category.assoc φ i' e.hom, hφ]
  exact torFiltrationImageIso_inv_inclusion f N M n i

/-- Every map between filtration stages is monic because both stages are subobjects of Tor. -/
instance torFiltrationMap_mono (f : R →+* S) (N : ModuleCat.{u} S)
    (M : ModuleCat.{u} R) (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    Mono (torFiltrationMap f N M n hij) :=
  mono_of_mono_fac (torFiltrationMap_ι f N M n hij)

/-- The degree-n Tor filtration has no negative stages. -/
theorem torFiltration_negative_isZero (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) (i : ℤ) (hi : i < 0) :
    IsZero (torFiltration f N M n (i : EInt)) :=
  IsZero.of_epi (factorThruImage (torStageMap f N M n (i : EInt)))
    ((coefficientBicomplex f N M).isZero_partialTotalSpectralObjectHObj_bot_to_neg
      (-(n : ℤ)) i hi)

/-- A stage containing n is the full ordinary Torₙ, by the original finite endpoint
exhaustion and its actual image transport. -/
theorem torFiltration_exhaustive (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n i : ℕ) (hni : n ≤ i) :
    IsIso (torFiltrationι f N M n ((i : ℤ) : EInt)) := by
  letI := torEndpointFiltration_exhaustive f N M n i hni
  rw [← torFiltrationImageIso_inv_inclusion]
  infer_instance

/-- Actual image transport identifies the old endpoint quotient with the successive
quotient of the ordinary Tor filtration. -/
def torFiltrationQuotientIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    cokernel ((coefficientBicomplex f N M).partialTotalSpectralObject.
      stableIntervalImageMap (-(n : ℤ)) hij) ≅ cokernel (torFiltrationMap f N M n hij) :=
  cokernel.mapIso _ _ (torFiltrationImageIso f N M n i) (torFiltrationImageIso f N M n j)
    (by simp only [torFiltrationMap, Category.assoc, Iso.hom_inv_id_assoc])

/-- Every sufficiently late coordinate is the actual p-th successive quotient in
Tor_(p+q). This is the change-of-rings convergence identification, not a supplied field. -/
def stablePageTorFiltrationIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 2 ≤ r) :
    ((spectralSequence f N M).page r hr).X (p, q) ≅
      cokernel (torFiltrationMap f N M (p + q)
        (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat.le₁₂ (p, q))) := by
  let e := stableTorPageImageIso f N M r hr p q hp hq
  have hn : -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ) := by omega
  exact e ≪≫ (by
    rw [← hn]
    exact torFiltrationQuotientIso f N M (p + q) _)

/-- Page r≥n+2 computes every filtration quotient in total degree n uniformly.
Only the actual finite diagonal p+q=n is used; no coefficient-flatness is required. -/
def totalDegreeStableTorFiltrationIso (f : R →+* S) (N : ModuleCat.{u} S)
    (M : ModuleCat.{u} R) (n : ℕ) (r : ℤ) (hnr : (n : ℤ) + 2 ≤ r)
    (p q : ℕ) (hpq : p + q = n) :
    ((spectralSequence f N M).page r (by omega)).X (p, q) ≅
      cokernel (torFiltrationMap f N M (p + q)
        (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat.le₁₂ (p, q))) :=
  stablePageTorFiltrationIso f N M r (by omega) p q (by omega) (by omega)

/-- The actual coefficient map on endpoint images, transported into the Tor filtration. -/
def torFiltrationCoefficientMap (f : R →+* S) {N N' : ModuleCat.{u} S}
    (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) (i : EInt) :
    torFiltration f N M n i ⟶ torFiltration f N' M n i :=
  (torFiltrationImageIso f N M n i).inv ≫
    (partialTotalSpectralObjectMap (coefficientBicomplexMap f g M)).
      stableIntervalImageMap (-(n : ℤ)) i ≫ (torFiltrationImageIso f N' M n i).hom

/-- Actual coefficient maps preserve each inclusion into the ordinary Tor abutment. -/
@[reassoc]
theorem torFiltrationCoefficientMap_ι (f : R →+* S) {N N' : ModuleCat.{u} S}
    (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) (i : EInt) :
    torFiltrationCoefficientMap f g M n i ≫ torFiltrationι f N' M n i =
      torFiltrationι f N M n i ≫ abutmentCoefficientMap f g M n := by
  let φ := coefficientBicomplexMap f g M
  let Φ := partialTotalSpectralObjectMap φ
  let a := Φ.stableIntervalImageMap (-(n : ℤ)) i
  let b := partialTotalEndpointMap φ n
  let i' := image.ι ((coefficientBicomplex f N' M).partialTotalSpectralObject.
    stableIntervalStepToAbutment (-(n : ℤ)) i)
  let e := endpointTorIso f N' M n
  have ha : a ≫ i' = image.ι ((coefficientBicomplex f N M).partialTotalSpectralObject.
      stableIntervalStepToAbutment (-(n : ℤ)) i) ≫ b := Φ.stableIntervalImageMap_ι _ _
  simp only [torFiltrationCoefficientMap, Category.assoc]
  rw [torFiltrationImageIso_hom_ι]
  change (torFiltrationImageIso f N M n i).inv ≫ a ≫ i' ≫ e.hom = _
  rw [← Category.assoc a i' e.hom, ha, Category.assoc,
    endpointTorIso_coefficient_naturality]
  have hi := torFiltrationImageIso_inv_inclusion f N M n i
  simpa only [Category.assoc] using congrArg (fun k => k ≫ abutmentCoefficientMap f g M n) hi

/-- The actual coefficient map preserves the maps between successive Tor stages. -/
theorem torFiltrationMap_coefficient_naturality (f : R →+* S) {N N' : ModuleCat.{u} S}
    (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    torFiltrationCoefficientMap f g M n i ≫ torFiltrationMap f N' M n hij =
      torFiltrationMap f N M n hij ≫ torFiltrationCoefficientMap f g M n j := by
  apply (cancel_mono (torFiltrationι f N' M n j)).1
  rw [Category.assoc, torFiltrationMap_ι, torFiltrationCoefficientMap_ι,
    Category.assoc, torFiltrationCoefficientMap_ι, ← Category.assoc, torFiltrationMap_ι]

end ModuleCat.DerivedTensor.ChangeOfRingsTor
