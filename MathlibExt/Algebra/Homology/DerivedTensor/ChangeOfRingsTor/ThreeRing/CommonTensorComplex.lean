/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.CoefficientComposition

/-!
# The actual common projective tensor complex for three-ring Tor

Retain a supplied genuine projective resolution Q of M. Composite scalar extension gives
a chain complex over T; tensoring with N and exact restriction gives an R-valued chain
complex. Native projective-resolution computation and the existing balanced composite
comparison identify its homology with ordinary R-Tor of restricted N and M.

The native scalar-composition chain isomorphism compares this complex with the model
obtained by actually extending Q first to S and then to T. Input and coefficient maps
preserve that actual comparison. No augmentation after a nonflat scalar extension is
assumed to be a QI, and no desired Tor computation is supplied as input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The actual R-valued tensor complex of the compositely extended original projective resolution. -/
def commonTensorComplex (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).obj
    ((chainScalarExtension (g.comp f)).obj Q.complex)

/-- The same original resolution actually extended in two steps before coefficient tensoring. -/
def iteratedTensorComplex (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).obj
    ((chainScalarExtension g).obj ((chainScalarExtension f).obj Q.complex))

/-- Actual scalar composition, mapped by the original coefficient functor, compares the two models. -/
def commonToIteratedIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    commonTensorComplex f g N Q ≅ iteratedTensorComplex f g N Q :=
  ((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).mapIso
    (chainScalarCompositionIso f g Q.complex)

/-- An actual projective-resolution chain comparison gives the original common model map. -/
def commonTensorMap (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M M' : ModuleCat.{u} R} {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}
    (ν : Q.complex ⟶ Q'.complex) : commonTensorComplex f g N Q ⟶ commonTensorComplex f g N Q' :=
  ((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).map
    ((chainScalarExtension (g.comp f)).map ν)

/-- The same actual comparison mapped through both scalar-extension steps. -/
def iteratedTensorMap (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M M' : ModuleCat.{u} R} {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}
    (ν : Q.complex ⟶ Q'.complex) : iteratedTensorComplex f g N Q ⟶ iteratedTensorComplex f g N Q' :=
  ((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).map
    ((chainScalarExtension g).map ((chainScalarExtension f).map ν))

/-- The actual common-to-iterated comparison preserves all original projective chain maps. -/
@[reassoc]
theorem commonToIteratedIso_naturality (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M M' : ModuleCat.{u} R} {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}
    (ν : Q.complex ⟶ Q'.complex) :
    commonTensorMap f g N ν ≫ (commonToIteratedIso f g N Q').hom =
      (commonToIteratedIso f g N Q).hom ≫ iteratedTensorMap f g N ν := by
  simpa only [Functor.map_comp] using
    congrArg ((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).map
      (chainScalarCompositionIso_naturality f g ν)

/-- Actual tensor coefficient transformations on the common complex. -/
def commonTensorCoefficientMap (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    commonTensorComplex f g N Q ⟶ commonTensorComplex f g N' Q :=
  (NatTrans.mapHomologicalComplex (coefficientTransformation (g.comp f) h) (.down ℕ)).app
    ((chainScalarExtension (g.comp f)).obj Q.complex)

/-- The same coefficient transformation on the actually iterated extension model. -/
def iteratedTensorCoefficientMap (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    iteratedTensorComplex f g N Q ⟶ iteratedTensorComplex f g N' Q :=
  (NatTrans.mapHomologicalComplex (coefficientTransformation (g.comp f) h) (.down ℕ)).app
    ((chainScalarExtension g).obj ((chainScalarExtension f).obj Q.complex))

/-- Native coefficient naturality preserves the actual scalar-composition model comparison. -/
@[reassoc]
theorem commonToIteratedIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    commonTensorCoefficientMap f g h Q ≫ (commonToIteratedIso f g N' Q).hom =
      (commonToIteratedIso f g N Q).hom ≫ iteratedTensorCoefficientMap f g h Q :=
  ((NatTrans.mapHomologicalComplex (coefficientTransformation (g.comp f) h) (.down ℕ)).
    naturality (chainScalarCompositionIso f g Q.complex).hom).symm

/-- The inverse actual scalar model comparison preserves each projective chain map. -/
@[reassoc]
theorem commonToIteratedIso_inv_naturality (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M M' : ModuleCat.{u} R} {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}
    (ν : Q.complex ⟶ Q'.complex) :
    iteratedTensorMap f g N ν ≫ (commonToIteratedIso f g N Q').inv =
      (commonToIteratedIso f g N Q).inv ≫ commonTensorMap f g N ν := by
  have h := congrArg (fun a => (commonToIteratedIso f g N Q).inv ≫ a ≫
    (commonToIteratedIso f g N Q').inv) (commonToIteratedIso_naturality f g N ν)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

/-- The inverse actual scalar model comparison preserves every T-linear coefficient map. -/
@[reassoc]
theorem commonToIteratedIso_inv_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    iteratedTensorCoefficientMap f g h Q ≫ (commonToIteratedIso f g N' Q).inv =
      (commonToIteratedIso f g N Q).inv ≫ commonTensorCoefficientMap f g h Q := by
  have hw := congrArg (fun a => (commonToIteratedIso f g N Q).inv ≫ a ≫
    (commonToIteratedIso f g N' Q).inv) (commonToIteratedIso_coefficient_naturality f g h Q)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using hw.symm

/-- The actual common projective tensor complex computes ordinary R-Tor of the restricted coefficient. -/
def commonTensorTorIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (commonTensorComplex f g N Q).homology n ≅ abutment (g.comp f) N M n := by
  letI := scalarExtension_additive (g.comp f)
  let χ := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension (g.comp f) ⋙ targetCoefficient f g N)) (.down ℕ)
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℕ) n).mapIso
      (χ.app Q.complex) ≪≫
    (Q.isoLeftDerivedObj (scalarExtension (g.comp f) ⋙ targetCoefficient f g N) n).symm ≪≫
    (compositeOrdinaryTorIso (g.comp f) N n).app M

/-- Actually iterated scalar extension computes the same ordinary Tor through the earned chain comparison. -/
def iteratedTensorTorIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (iteratedTensorComplex f g N Q).homology n ≅ abutment (g.comp f) N M n :=
  HomologicalComplex.homologyMapIso (commonToIteratedIso f g N Q).symm n ≪≫
    commonTensorTorIso f g N Q n

/-- The actual common model computation preserves any augmentation-compatible projective input lift. -/
theorem commonTensorTorIso_input_naturality (f : R →+* S) (g : S →+* T)
    (N : ModuleCat.{u} T) {M M' : ModuleCat.{u} R} (k : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M') (ν : Q.complex ⟶ Q'.complex)
    (hν : ν.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ k) (n : ℕ) :
    HomologicalComplex.homologyMap (commonTensorMap f g N ν) n ≫ (commonTensorTorIso f g N Q' n).hom =
      (commonTensorTorIso f g N Q n).hom ≫ moduleTorMap (g.comp f) N k n := by
  letI := scalarExtension_additive (g.comp f)
  let H := scalarExtension (g.comp f) ⋙ targetCoefficient f g N
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℕ) n
  let χ := Functor.mapHomologicalComplexCompIso (Iso.refl H) (.down ℕ)
  let a := T.mapIso (χ.app Q.complex)
  let a' := T.mapIso (χ.app Q'.complex)
  let b := (Q.isoLeftDerivedObj H n).symm
  let b' := (Q'.isoLeftDerivedObj H n).symm
  let c := (compositeOrdinaryTorIso (g.comp f) N n).app M
  let c' := (compositeOrdinaryTorIso (g.comp f) N n).app M'
  have ha := congrArg T.map (χ.hom.naturality ν)
  have hb := (ProjectiveResolution.isoLeftDerivedObj_inv_naturality k Q Q' ν hν H n).symm
  have hc := (compositeOrdinaryTorIso (g.comp f) N n).hom.naturality k
  have sa : CommSq a.hom (T.map (commonTensorMap f g N ν))
      (T.map ((H.mapHomologicalComplex (.down ℕ)).map ν)) a'.hom :=
    ⟨by simpa only [Functor.map_comp] using ha.symm⟩
  have sb : CommSq b.hom (T.map ((H.mapHomologicalComplex (.down ℕ)).map ν))
      ((H.leftDerived n).map k) b'.hom := ⟨hb.symm⟩
  have sc : CommSq c.hom ((H.leftDerived n).map k) (moduleTorMap (g.comp f) N k n) c'.hom := ⟨hc.symm⟩
  exact (sa.horiz_comp (sb.horiz_comp sc)).w.symm

/-- The common-model computation preserves every actual T-linear coefficient map. -/
theorem commonTensorTorIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) :
    HomologicalComplex.homologyMap (commonTensorCoefficientMap f g h Q) n ≫
        (commonTensorTorIso f g N' Q n).hom =
      (commonTensorTorIso f g N Q n).hom ≫ abutmentCoefficientMap (g.comp f) h M n := by
  letI := scalarExtension_additive (g.comp f)
  let F := scalarExtension (g.comp f)
  let α := whiskerLeft F (coefficientTransformation (g.comp f) h)
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℕ) n
  let χ := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ targetCoefficient f g N)) (.down ℕ)
  let χ' := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ targetCoefficient f g N')) (.down ℕ)
  let a := T.mapIso (χ.app Q.complex)
  let a' := T.mapIso (χ'.app Q.complex)
  let b := (Q.isoLeftDerivedObj (F ⋙ targetCoefficient f g N) n).symm
  let b' := (Q.isoLeftDerivedObj (F ⋙ targetCoefficient f g N') n).symm
  let c := (compositeOrdinaryTorIso (g.comp f) N n).app M
  let c' := (compositeOrdinaryTorIso (g.comp f) N' n).app M
  let m₀ := T.map (commonTensorCoefficientMap f g h Q)
  let m₁ := T.map ((NatTrans.mapHomologicalComplex α (.down ℕ)).app Q.complex)
  let m₂ := (NatTrans.leftDerived α n).app M
  let m₃ := abutmentCoefficientMap (g.comp f) h M n
  have hχ : commonTensorCoefficientMap f g h Q ≫ (χ'.app Q.complex).hom =
      (χ.app Q.complex).hom ≫ (NatTrans.mapHomologicalComplex α (.down ℕ)).app Q.complex := by
    apply HomologicalComplex.hom_ext
    intro i
    change (coefficientTransformation (g.comp f) h).app (F.obj (Q.complex.X i)) ≫ 𝟙 _ =
      𝟙 _ ≫ (coefficientTransformation (g.comp f) h).app (F.obj (Q.complex.X i))
    simp only [Category.comp_id, Category.id_comp]
  have ha : m₀ ≫ a'.hom = a.hom ≫ m₁ := by
    simpa only [Functor.map_comp] using congrArg T.map hχ
  have hb : m₁ ≫ b'.hom = b.hom ≫ m₂ :=
    Q.isoLeftDerivedObj_inv_naturality_functor α n
  have hc : m₂ ≫ c'.hom = c.hom ≫ m₃ :=
    congrArg (fun τ => τ.app M) (compositeOrdinaryTorIso_coefficient_naturality (g.comp f) h n)
  have sa : CommSq a.hom m₀ m₁ a'.hom := ⟨ha.symm⟩
  have sb : CommSq b.hom m₁ m₂ b'.hom := ⟨hb.symm⟩
  have sc : CommSq c.hom m₂ m₃ c'.hom := ⟨hc.symm⟩
  exact (sa.horiz_comp (sb.horiz_comp sc)).w.symm

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
