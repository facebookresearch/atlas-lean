/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.DerivedTotalModels

/-!
# Native unit laws on the actual scalar chain models

The native extension/restriction adjunction supplies scalar extension by the identity
as the identity module functor. Mapping that actual isomorphism gives the unit comparison
on the original projective chain models. The native left and right scalar-composition unit
laws therefore give the same laws in every actual chain degree.

After arbitrary target coefficient tensoring and exact restriction, the corresponding
homology comparison retains the same unit maps. These laws use the actual extension maps,
not an assumed coherent model-independence datum or an ordinary nonflat augmentation QI.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual native identity scalar extension gives a unit on chain complexes. -/
def chainScalarIdentityNatIso (R : Type u) [CommRing R] :
    chainScalarExtension (RingHom.id R) ≅ 𝟭 (ChainComplex (ModuleCat.{u} R) ℕ) := by
  letI := scalarExtension_additive (RingHom.id R)
  exact NatIso.mapHomologicalComplex (ModuleCat.extendScalarsId R) (.down ℕ) ≪≫
    Functor.mapHomologicalComplexIdIso (ModuleCat.{u} R) (.down ℕ)

/-- The unit comparison on one actual original chain complex. -/
def chainScalarIdentityIso (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (chainScalarExtension (RingHom.id R)).obj K ≅ K :=
  (chainScalarIdentityNatIso R).app K

/-- The actual scalar identity comparison preserves each original chain map. -/
@[reassoc]
theorem chainScalarIdentityIso_naturality
    {K K' : ChainComplex (ModuleCat.{u} R) ℕ} (ν : K ⟶ K') :
    (chainScalarExtension (RingHom.id R)).map ν ≫ (chainScalarIdentityIso K').hom =
      (chainScalarIdentityIso K).hom ≫ ν :=
  (chainScalarIdentityNatIso R).hom.naturality ν

/-- Native scalar composition has the actual left unit on chain models. -/
theorem chainScalarComposition_left_unit (f : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (chainScalarCompositionIso (RingHom.id R) f K).hom ≫
        (chainScalarExtension f).map (chainScalarIdentityIso K).hom =
      𝟙 ((chainScalarExtension f).obj K) := by
  apply HomologicalComplex.hom_ext
  intro i
  have h := congrArg (fun α => α.app (K.X i)) (ModuleCat.extendScalars_id_comp f)
  simpa only [chainScalarCompositionIso, chainScalarCompositionNatIso,
    chainScalarIdentityIso, chainScalarIdentityNatIso, NatIso.mapHomologicalComplex,
    Functor.mapHomologicalComplexCompIso, Functor.mapHomologicalComplexIdIso,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_hom_app, NatTrans.comp_app,
    NatTrans.mapHomologicalComplex_app_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.id_f,
    Category.assoc, Category.comp_id] using h

/-- Native scalar composition has the actual right unit on chain models. -/
theorem chainScalarComposition_right_unit (f : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (chainScalarCompositionIso f (RingHom.id S) K).hom ≫
        (chainScalarIdentityIso ((chainScalarExtension f).obj K)).hom =
      𝟙 ((chainScalarExtension f).obj K) := by
  apply HomologicalComplex.hom_ext
  intro i
  have h := congrArg (fun α => α.app (K.X i)) (ModuleCat.extendScalars_comp_id f)
  simpa only [chainScalarCompositionIso, chainScalarCompositionNatIso,
    chainScalarIdentityIso, chainScalarIdentityNatIso, NatIso.mapHomologicalComplex,
    Functor.mapHomologicalComplexCompIso, Functor.mapHomologicalComplexIdIso,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_hom_app, NatTrans.comp_app,
    NatTrans.mapHomologicalComplex_app_f, HomologicalComplex.comp_f,
    HomologicalComplex.id_f, Category.assoc, Category.comp_id] using h

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
