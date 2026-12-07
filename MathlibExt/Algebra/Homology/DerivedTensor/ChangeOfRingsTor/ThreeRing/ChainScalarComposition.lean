/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.Composition
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ModuleComparison

/-!
# Actual scalar composition on the projective chain models

Map a supplied actual projective chain complex through scalar extension. The native
extension/restriction adjunction supplies the composite-extension module isomorphism, and
the native map-complex operation gives its actual chain comparison. The ordinary module
associativity law gives the same law on those chain maps, with the original coefficient
maps and no scalar-flatness condition.

These models keep the original projective resolution. No augmentation after nonflat
scalar extension is assumed to be a quasi-isomorphism. Existing cochain and full-derived
fixed-projective scalar-composition APIs remain the supplied public providers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- The actual native scalar-extension operation on nonnegative projective chain models. -/
def chainScalarExtension (f : R →+* S) :
    ChainComplex (ModuleCat.{u} R) ℕ ⥤ ChainComplex (ModuleCat.{u} S) ℕ := by
  letI := scalarExtension_additive f
  exact (scalarExtension f).mapHomologicalComplex (.down ℕ)

/-- The actual composite scalar-extension chain functor is naturally iterated extension. -/
def chainScalarCompositionNatIso (f : R →+* S) (g : S →+* T) :
    chainScalarExtension (g.comp f) ≅ chainScalarExtension f ⋙ chainScalarExtension g := by
  letI := scalarExtension_additive f
  letI := scalarExtension_additive g
  letI := scalarExtension_additive (g.comp f)
  exact NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (.down ℕ) ≪≫
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (scalarExtension f ⋙ scalarExtension g)) (.down ℕ)).symm

/-- The actual complex comparison on a supplied chain model, before any localization. -/
def chainScalarCompositionIso (f : R →+* S) (g : S →+* T)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (chainScalarExtension (g.comp f)).obj K ≅
      (chainScalarExtension g).obj ((chainScalarExtension f).obj K) :=
  (chainScalarCompositionNatIso f g).app K

/-- Composite extension preserves every actual input chain map. -/
@[reassoc]
theorem chainScalarCompositionIso_naturality (f : R →+* S) (g : S →+* T)
    {K K' : ChainComplex (ModuleCat.{u} R) ℕ} (ν : K ⟶ K') :
    (chainScalarExtension (g.comp f)).map ν ≫ (chainScalarCompositionIso f g K').hom =
      (chainScalarCompositionIso f g K).hom ≫
        (chainScalarExtension g).map ((chainScalarExtension f).map ν) :=
  (chainScalarCompositionNatIso f g).hom.naturality ν

/-- The inverse actual chain comparison preserves the same original chain map. -/
@[reassoc]
theorem chainScalarCompositionIso_inv_naturality (f : R →+* S) (g : S →+* T)
    {K K' : ChainComplex (ModuleCat.{u} R) ℕ} (ν : K ⟶ K') :
    (chainScalarExtension g).map ((chainScalarExtension f).map ν) ≫
        (chainScalarCompositionIso f g K').inv =
      (chainScalarCompositionIso f g K).inv ≫ (chainScalarExtension (g.comp f)).map ν :=
  (chainScalarCompositionNatIso f g).inv.naturality ν

/-- Every composite scalar image of an actual projective term is projective over T. -/
theorem composite_term_projective (f : R →+* S) (g : S →+* T)
    (M : ModuleCat.{u} R) (Q : ProjectiveResolution M) (i : ℕ) :
    Projective (((chainScalarExtension (g.comp f)).obj Q.complex).X i) :=
  scalarExtension_projective (g.comp f) (Q.complex.X i)

/-- Every successively extended original projective term is projective over T. -/
theorem iterated_term_projective (f : R →+* S) (g : S →+* T)
    (M : ModuleCat.{u} R) (Q : ProjectiveResolution M) (i : ℕ) :
    Projective (((chainScalarExtension g).obj ((chainScalarExtension f).obj Q.complex)).X i) := by
  letI := scalarExtension_projective f (Q.complex.X i)
  exact scalarExtension_projective g ((scalarExtension f).obj (Q.complex.X i))

/-- Three actual scalar-extension steps satisfy native associativity on the original chain model. -/
theorem chainScalarComposition_assoc (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (chainScalarCompositionIso (g.comp f) h K).hom ≫
        (chainScalarExtension h).map (chainScalarCompositionIso f g K).hom =
      (chainScalarCompositionIso f (h.comp g) K).hom ≫
        (chainScalarCompositionIso g h ((chainScalarExtension f).obj K)).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  have hx := congrArg (fun α => α.app (K.X i)) (ModuleCat.extendScalars_assoc f g h)
  simpa only [chainScalarCompositionIso, chainScalarCompositionNatIso,
    NatIso.mapHomologicalComplex, Functor.mapHomologicalComplexCompIso,
    NatTrans.mapHomologicalComplex_app_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, NatTrans.comp_app,
    Category.assoc, Category.comp_id] using hx

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
