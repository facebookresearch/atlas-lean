/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.CartanEilenbergModels

/-!
# Input and coefficient naturality of the actual three-ring Tor roofs

Actual augmentation-compatible projective chain maps have strict CE comparisons at both
scalar stages by the existing comparison theorem. Their native total maps preserve the
original mapped augmentations. Native scalar-composition and composite-complex naturality
then preserve the common original-resolution tensor complex.

The two augmentation roofs therefore make the total-homology comparison natural in the
module input and arbitrary T-linear coefficient maps. The comparison data store only the
actual projective/CE maps and original augmentation equation, with no desired total, Tor
or page compatibility law included as a field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Genuine projective and two-stage CE comparison data over an original module input map. -/
structure InputComparison (f : R →+* S) (g : S →+* T) {M M' : ModuleCat.{u} R}
    (k : M ⟶ M') (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M') where
  resolutionHom : Q.complex ⟶ Q'.complex
  comm_π_zero : resolutionHom.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ k
  stageHom : HomologicalComplex.CartanEilenbergResolution.Hom (scalarCE f Q) (scalarCE f Q')
    ((chainScalarExtension f).map resolutionHom)
  targetHom : HomologicalComplex.CartanEilenbergResolution.Hom
    (scalarCE (g.comp f) Q) (scalarCE (g.comp f) Q')
    ((chainScalarExtension (g.comp f)).map resolutionHom)

/-- Native projective lifts and actual strict CE existence supply comparison data for every input map. -/
def InputComparison.choose (f : R →+* S) (g : S →+* T) {M M' : ModuleCat.{u} R}
    (k : M ⟶ M') (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M') :
    InputComparison f g k Q Q' := by
  let ν := ProjectiveResolution.lift k Q Q'
  exact ⟨ν, ProjectiveResolution.lift_commutes_zero k Q Q',
    (HomologicalComplex.CartanEilenbergResolution.nonempty_hom (scalarCE f Q) (scalarCE f Q')
      ((chainScalarExtension f).map ν)).some,
    (HomologicalComplex.CartanEilenbergResolution.nonempty_hom
      (scalarCE (g.comp f) Q) (scalarCE (g.comp f) Q')
      ((chainScalarExtension (g.comp f)).map ν)).some⟩

variable {f : R →+* S} {g : S →+* T} {M M' : ModuleCat.{u} R} {k : M ⟶ M'}
  {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}

/-- The native S-stage total map of the actual strict input comparison. -/
def stageTotalInputMap (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) :
    stageTotal f g N Q ⟶ stageTotal f g N Q' :=
  total.map ((((stageCoefficient f g N).mapHomologicalComplex (.down ℕ)).
    mapHomologicalComplex (.down ℕ)).map d.stageHom.bicomplexHom) (.down ℕ)

/-- The native T-stage total map of the same original module input comparison. -/
def targetTotalInputMap (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) :
    targetTotal f g N Q ⟶ targetTotal f g N Q' :=
  total.map ((((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).
    mapHomologicalComplex (.down ℕ)).map d.targetHom.bicomplexHom) (.down ℕ)

/-- The actual S-stage augmentation retains its original projective input map in the common model. -/
@[reassoc]
theorem stageToCommonAugmentation_input_naturality
    (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) :
    stageTotalInputMap d N ≫ stageToCommonAugmentation f g N Q' =
      stageToCommonAugmentation f g N Q ≫ commonTensorMap f g N d.resolutionHom := by
  letI := scalarExtension_additive g
  let χ := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension g ⋙ targetCoefficient f g N)) (.down ℕ)
  have h₁ := d.stageHom.mappedTotalAugmentation_naturality (stageCoefficient f g N)
  have h₂ := χ.inv.naturality ((chainScalarExtension f).map d.resolutionHom)
  have h₃ := commonToIteratedIso_inv_naturality f g N d.resolutionHom
  simp only [stageToCommonAugmentation, stageToIteratedAugmentation, Category.assoc]
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc, h₂,
    Category.assoc, h₃, ← Category.assoc]

/-- The actual T-stage augmentation retains the same common-model input map. -/
@[reassoc]
theorem targetToCommonAugmentation_input_naturality
    (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) :
    targetTotalInputMap d N ≫ targetToCommonAugmentation f g N Q' =
      targetToCommonAugmentation f g N Q ≫ commonTensorMap f g N d.resolutionHom :=
  d.targetHom.mappedTotalAugmentation_naturality (targetCoefficient f g N)

/-- The actual coefficient map of the native S-stage total. -/
def stageTotalCoefficientMap (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageTotal f g N Q ⟶ stageTotal f g N' Q :=
  total.map (mapBicomplexCoefficient (scalarCE f Q).bicomplex (stageCoefficientMap f g h)) (.down ℕ)

/-- The same original T-linear coefficient map on the actual T-stage total. -/
def targetTotalCoefficientMap (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    targetTotal f g N Q ⟶ targetTotal f g N' Q :=
  total.map (mapBicomplexCoefficient (scalarCE (g.comp f) Q).bicomplex
    (coefficientTransformation (g.comp f) h)) (.down ℕ)

/-- Native coefficient transformations preserve the actual S-stage common augmentation. -/
@[reassoc]
theorem stageToCommonAugmentation_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageTotalCoefficientMap f g h Q ≫ stageToCommonAugmentation f g N' Q =
      stageToCommonAugmentation f g N Q ≫ commonTensorCoefficientMap f g h Q := by
  letI := scalarExtension_additive g
  let χ := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension g ⋙ targetCoefficient f g N)) (.down ℕ)
  let χ' := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension g ⋙ targetCoefficient f g N')) (.down ℕ)
  have h₁ := (scalarCE f Q).mappedTotalAugmentation_coefficient_naturality (stageCoefficientMap f g h)
  have h₂ : (NatTrans.mapHomologicalComplex (stageCoefficientMap f g h) (.down ℕ)).app
        (scalarInput f Q) ≫ (χ'.app (scalarInput f Q)).inv =
      (χ.app (scalarInput f Q)).inv ≫ iteratedTensorCoefficientMap f g h Q := by
    apply HomologicalComplex.hom_ext
    intro i
    change (coefficientTransformation (g.comp f) h).app
        ((scalarExtension g).obj ((scalarInput f Q).X i)) ≫ 𝟙 _ =
      𝟙 _ ≫ (coefficientTransformation (g.comp f) h).app
        ((scalarExtension g).obj ((scalarInput f Q).X i))
    simp only [Category.comp_id, Category.id_comp]
  have h₃ := commonToIteratedIso_inv_coefficient_naturality f g h Q
  simp only [stageToCommonAugmentation, stageToIteratedAugmentation, Category.assoc]
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc, h₂,
    Category.assoc, h₃, ← Category.assoc]

/-- Native coefficient transformations preserve the original T-stage common augmentation. -/
@[reassoc]
theorem targetToCommonAugmentation_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    targetTotalCoefficientMap f g h Q ≫ targetToCommonAugmentation f g N' Q =
      targetToCommonAugmentation f g N Q ≫ commonTensorCoefficientMap f g h Q :=
  (scalarCE (g.comp f) Q).mappedTotalAugmentation_coefficient_naturality
    (coefficientTransformation (g.comp f) h)

/-- The actual two-roof total-homology comparison preserves each genuine module input comparison. -/
theorem stageToTargetHomologyIso_input_naturality
    (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) (n : ℕ) :
    HomologicalComplex.homologyMap (stageTotalInputMap d N) n ≫
        (stageToTargetHomologyIso f g N Q' n).hom =
      (stageToTargetHomologyIso f g N Q n).hom ≫
        HomologicalComplex.homologyMap (targetTotalInputMap d N) n := by
  letI := targetToCommonAugmentation_quasiIso f g N Q'
  have hS := congrArg (fun ν => HomologicalComplex.homologyMap ν n)
    (stageToCommonAugmentation_input_naturality d N)
  have hT := congrArg (fun ν => HomologicalComplex.homologyMap ν n)
    (targetToCommonAugmentation_input_naturality d N)
  simp only [HomologicalComplex.homologyMap_comp] at hS hT
  apply (cancel_mono (HomologicalComplex.homologyMap (targetToCommonAugmentation f g N Q') n)).1
  rw [Category.assoc, stageToTargetHomologyIso_common, hS,
    Category.assoc, hT, ← Category.assoc, stageToTargetHomologyIso_common]

/-- The actual common-roof comparison preserves every T-linear coefficient map. -/
theorem stageToTargetHomologyIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) :
    HomologicalComplex.homologyMap (stageTotalCoefficientMap f g h Q) n ≫
        (stageToTargetHomologyIso f g N' Q n).hom =
      (stageToTargetHomologyIso f g N Q n).hom ≫
        HomologicalComplex.homologyMap (targetTotalCoefficientMap f g h Q) n := by
  letI := targetToCommonAugmentation_quasiIso f g N' Q
  have hS := congrArg (fun ν => HomologicalComplex.homologyMap ν n)
    (stageToCommonAugmentation_coefficient_naturality f g h Q)
  have hT := congrArg (fun ν => HomologicalComplex.homologyMap ν n)
    (targetToCommonAugmentation_coefficient_naturality f g h Q)
  simp only [HomologicalComplex.homologyMap_comp] at hS hT
  apply (cancel_mono (HomologicalComplex.homologyMap (targetToCommonAugmentation f g N' Q) n)).1
  rw [Category.assoc, stageToTargetHomologyIso_common, hS,
    Category.assoc, hT, ← Category.assoc, stageToTargetHomologyIso_common]

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
