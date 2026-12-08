/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.BivariantNaturality
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.TorFiltration

/-!
# Module-input maps of the actual finite Tor filtration

The actual CE input comparison gives a map of completed partial-total filtrations and of
its endpoint images. Transport through the earned ordinary R-Tor comparisons gives maps
between the actual Tor filtration subobjects. Their inclusions preserve the ordinary Tor
input map, making them independent of the genuine projective/CE comparison choices.

The stage maps form module-input functors and preserve successive stage inclusions. They
also commute with the existing S-coefficient maps. Thus the finite ordinary Tor filtration
and its quotient maps use the same actual input and coefficient maps as the Tor sequence.
No filtration compatibility or desired graded-map equation is supplied as a certificate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]
  {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}

/-- The actual module-input endpoint-image map, transported into the ordinary Tor filtration. -/
def moduleFiltrationInputMap (d : ModuleComparison f g) (N : ModuleCat.{u} S)
    (n : ℕ) (i : EInt) : torFiltration f N M n i ⟶ torFiltration f N M' n i :=
  (torFiltrationImageIso f N M n i).inv ≫
    (partialTotalSpectralObjectMap (moduleBicomplexMap d N)).stableIntervalImageMap (-(n : ℤ)) i ≫
      (torFiltrationImageIso f N M' n i).hom

/-- The actual filtration input map preserves the ordinary R-Tor inclusion. -/
@[reassoc]
theorem moduleFiltrationInputMap_ι (d : ModuleComparison f g) (N : ModuleCat.{u} S)
    (n : ℕ) (i : EInt) :
    moduleFiltrationInputMap d N n i ≫ torFiltrationι f N M' n i =
      torFiltrationι f N M n i ≫ moduleTorMap f N g n := by
  let Φ := partialTotalSpectralObjectMap (moduleBicomplexMap d N)
  let α := Φ.stableIntervalImageMap (-(n : ℤ)) i
  let i' := image.ι ((coefficientBicomplex f N M').partialTotalSpectralObject.
    stableIntervalStepToAbutment (-(n : ℤ)) i)
  let e' := endpointTorIso f N M' n
  have hα : α ≫ i' = image.ι ((coefficientBicomplex f N M).partialTotalSpectralObject.
      stableIntervalStepToAbutment (-(n : ℤ)) i) ≫ moduleEndpointMap d N n :=
    Φ.stableIntervalImageMap_ι _ _
  apply (cancel_epi (torFiltrationImageIso f N M n i).hom).1
  simp only [moduleFiltrationInputMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [torFiltrationImageIso_hom_ι]
  change α ≫ i' ≫ e'.hom = _
  rw [← Category.assoc α i' e'.hom, hα, Category.assoc, endpointTorIso_module_naturality]
  exact (torFiltrationImageIso_hom_ι_assoc f N M n i (moduleTorMap f N g n)).symm

/-- The actual filtration map is independent of the projective and strict CE comparison choices. -/
theorem moduleFiltrationInputMap_comparison_independent
    (d e : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) (i : EInt) :
    moduleFiltrationInputMap d N n i = moduleFiltrationInputMap e N n i := by
  apply (cancel_mono (torFiltrationι f N M' n i)).1
  exact (moduleFiltrationInputMap_ι d N n i).trans (moduleFiltrationInputMap_ι e N n i).symm

/-- Actual module-input maps preserve every inclusion between Tor filtration stages. -/
theorem moduleFiltrationInputMap_stage_naturality (d : ModuleComparison f g)
    (N : ModuleCat.{u} S) (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    moduleFiltrationInputMap d N n i ≫ torFiltrationMap f N M' n hij =
      torFiltrationMap f N M n hij ≫ moduleFiltrationInputMap d N n j := by
  apply (cancel_mono (torFiltrationι f N M' n j)).1
  rw [Category.assoc, torFiltrationMap_ι, moduleFiltrationInputMap_ι,
    Category.assoc, moduleFiltrationInputMap_ι, ← Category.assoc, torFiltrationMap_ι]

/-- Each actual finite filtration stage is a functor of the R-module input. -/
def moduleFiltrationFunctor (f : R →+* S) (N : ModuleCat.{u} S) (n : ℕ) (i : EInt) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := torFiltration f N M n i
  map g := moduleFiltrationInputMap (ModuleComparison.choose f g) N n i
  map_id M := by
    apply (cancel_mono (torFiltrationι f N M n i)).1
    rw [moduleFiltrationInputMap_ι]
    simp only [moduleTorMap, Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp g h := by
    apply (cancel_mono (torFiltrationι f N _ n i)).1
    rw [moduleFiltrationInputMap_ι, Category.assoc, moduleFiltrationInputMap_ι,
      ← Category.assoc, moduleFiltrationInputMap_ι, Category.assoc]
    simp only [moduleTorMap, Functor.map_comp, Category.assoc]

/-- The ordinary Tor inclusion is a natural transformation of actual module-input functors. -/
def moduleFiltrationInclusion (f : R →+* S) (N : ModuleCat.{u} S) (n : ℕ) (i : EInt) :
    moduleFiltrationFunctor f N n i ⟶
      (((curriedTensor (ModuleCat.{u} R)).obj ((ModuleCat.restrictScalars f).obj N)).leftDerived n) where
  app M := torFiltrationι f N M n i
  naturality {M M'} g := moduleFiltrationInputMap_ι (ModuleComparison.choose f g) N n i

/-- The actual input comparison and S-coefficient map commute on every Tor filtration stage. -/
theorem moduleFiltrationInputMap_coefficient_naturality
    (d : ModuleComparison f g) {N N' : ModuleCat.{u} S} (h : N ⟶ N') (n : ℕ) (i : EInt) :
    moduleFiltrationInputMap d N n i ≫ torFiltrationCoefficientMap f h M' n i =
      torFiltrationCoefficientMap f h M n i ≫ moduleFiltrationInputMap d N' n i := by
  apply (cancel_mono (torFiltrationι f N' M' n i)).1
  rw [Category.assoc, torFiltrationCoefficientMap_ι, ← Category.assoc,
    moduleFiltrationInputMap_ι, Category.assoc, moduleFiltrationInputMap_ι,
    ← Category.assoc, torFiltrationCoefficientMap_ι, Category.assoc,
    moduleTorMap_coefficient_naturality]

/-- The actual maps on successive filtration quotients, induced by the same module comparison. -/
def moduleFiltrationQuotientMap (d : ModuleComparison f g) (N : ModuleCat.{u} S)
    (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    cokernel (torFiltrationMap f N M n hij) ⟶ cokernel (torFiltrationMap f N M' n hij) :=
  cokernel.map (torFiltrationMap f N M n hij) (torFiltrationMap f N M' n hij)
    (moduleFiltrationInputMap d N n i) (moduleFiltrationInputMap d N n j)
    (moduleFiltrationInputMap_stage_naturality d N n hij).symm

/-- The actual quotient projection preserves the module input map on the upper stage. -/
@[reassoc]
theorem moduleFiltrationQuotientMap_π (d : ModuleComparison f g) (N : ModuleCat.{u} S)
    (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    cokernel.π (torFiltrationMap f N M n hij) ≫ moduleFiltrationQuotientMap d N n hij =
      moduleFiltrationInputMap d N n j ≫ cokernel.π (torFiltrationMap f N M' n hij) :=
  cokernel.π_map _ _ _ _ _

/-- The endpoint-to-Tor quotient comparison retains the actual upper-stage image map. -/
@[reassoc]
theorem torFiltrationQuotientIso_π (f : R →+* S) (N : ModuleCat.{u} S)
    (M : ModuleCat.{u} R) (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    cokernel.π ((coefficientBicomplex f N M).partialTotalSpectralObject.
        stableIntervalImageMap (-(n : ℤ)) hij) ≫ (torFiltrationQuotientIso f N M n hij).hom =
      (torFiltrationImageIso f N M n j).hom ≫ cokernel.π (torFiltrationMap f N M n hij) :=
  cokernel.π_map _ _ _ _ _

/-- The actual stable endpoint graded map computes the successive ordinary Tor quotient map.
Together with native late-page naturality, this identifies the maps on the convergent graded Tor. -/
theorem torFiltrationQuotientIso_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ)
    {i j : EInt} (hij : i ≤ j) :
    (partialTotalSpectralObjectMap (moduleBicomplexMap d N)).
        stableIntervalGradedMap (-(n : ℤ)) hij ≫ (torFiltrationQuotientIso f N M' n hij).hom =
      (torFiltrationQuotientIso f N M n hij).hom ≫ moduleFiltrationQuotientMap d N n hij := by
  let Φ := partialTotalSpectralObjectMap (moduleBicomplexMap d N)
  apply (cancel_epi (cokernel.π ((coefficientBicomplex f N M).partialTotalSpectralObject.
    stableIntervalImageMap (-(n : ℤ)) hij))).1
  rw [← Category.assoc, Φ.stableIntervalGradedMap_π, Category.assoc,
    torFiltrationQuotientIso_π, ← Category.assoc, torFiltrationQuotientIso_π,
    Category.assoc, moduleFiltrationQuotientMap_π]
  simp only [moduleFiltrationInputMap, Category.assoc, Iso.hom_inv_id_assoc]

/-- The successive quotient input map is independent of all actual projective/CE comparison choices. -/
theorem moduleFiltrationQuotientMap_comparison_independent
    (d e : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ)
    {i j : EInt} (hij : i ≤ j) :
    moduleFiltrationQuotientMap d N n hij = moduleFiltrationQuotientMap e N n hij := by
  apply (cancel_epi (cokernel.π (torFiltrationMap f N M n hij))).1
  rw [moduleFiltrationQuotientMap_π, moduleFiltrationQuotientMap_π,
    moduleFiltrationInputMap_comparison_independent d e]

/-- Every actual successive Tor-filtration quotient is a functor of the R-module input. -/
def moduleFiltrationQuotientFunctor (f : R →+* S) (N : ModuleCat.{u} S)
    (n : ℕ) {i j : EInt} (hij : i ≤ j) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := cokernel (torFiltrationMap f N M n hij)
  map g := moduleFiltrationQuotientMap (ModuleComparison.choose f g) N n hij
  map_id M := by
    apply (cancel_epi (cokernel.π (torFiltrationMap f N M n hij))).1
    rw [moduleFiltrationQuotientMap_π]
    change (moduleFiltrationFunctor f N n j).map (𝟙 M) ≫ _ = _ ≫ 𝟙 _
    rw [Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp g h := by
    apply (cancel_epi (cokernel.π (torFiltrationMap f N _ n hij))).1
    rw [moduleFiltrationQuotientMap_π, ← Category.assoc, moduleFiltrationQuotientMap_π,
      Category.assoc, moduleFiltrationQuotientMap_π, ← Category.assoc]
    exact congrArg (fun a => a ≫ cokernel.π (torFiltrationMap f N _ n hij))
      ((moduleFiltrationFunctor f N n j).map_comp g h)

/-- The actual successive-quotient projection is natural in the module input. -/
def moduleFiltrationQuotientProjection (f : R →+* S) (N : ModuleCat.{u} S)
    (n : ℕ) {i j : EInt} (hij : i ≤ j) :
    moduleFiltrationFunctor f N n j ⟶ moduleFiltrationQuotientFunctor f N n hij where
  app M := cokernel.π (torFiltrationMap f N M n hij)
  naturality {M M'} g := (moduleFiltrationQuotientMap_π (ModuleComparison.choose f g) N n hij).symm

end ModuleCat.DerivedTensor.ChangeOfRingsTor
