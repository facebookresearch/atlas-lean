/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.Associativity
public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactoryHomology

/-!
# Actual module scalar-extension models and composition

Native projective resolutions construct the scalar-extension module model in the homotopy
category. Mapping the genuine native scalar-composition isomorphism gives its actual
comparison with successively extending the same projective model. The comparison is
natural in the module input. Its homology is the existing S-valued scalar-extension Tor.

With a supplied standard derived category, native extension/localization sends these
actual models to the derived category and retains their projective computation and
composition. This construction does not require a global unbounded K-flat replacement,
and it does not replace derived scalar extension by ordinary nonflat module augmentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Native left derivation constructs the actual S-valued module scalar-extension homotopy model. -/
def scalarModuleHomotopyFactory (f : R →+* S) :
    ModuleCat.{u} R ⥤ HomotopyCategory (ModuleCat.{u} S) (.down ℕ) := by
  letI := scalarExtension_additive f
  exact (scalarExtension f).leftDerivedToHomotopyCategory

/-- Apply the second scalar extension to the actual first projective homotopy model. -/
def iteratedScalarModuleHomotopyFactory (f : R →+* S) (g : S →+* T) :
    ModuleCat.{u} R ⥤ HomotopyCategory (ModuleCat.{u} T) (.down ℕ) := by
  letI := scalarExtension_additive g
  exact scalarModuleHomotopyFactory f ⋙ (scalarExtension g).mapHomotopyCategory (.down ℕ)

/-- Actual native module-extension composition gives the genuine module homotopy-model comparison. -/
def scalarModuleHomotopyCompositionIso (f : R →+* S) (g : S →+* T) :
    scalarModuleHomotopyFactory (g.comp f) ≅ iteratedScalarModuleHomotopyFactory f g := by
  letI := scalarExtension_additive f
  letI := scalarExtension_additive g
  letI := scalarExtension_additive (g.comp f)
  let J := projectiveResolutions (ModuleCat.{u} R)
  let e := NatIso.mapHomotopyCategory (ModuleCat.extendScalarsComp f g) (.down ℕ) ≪≫
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (scalarExtension f ⋙ scalarExtension g)) (.down ℕ)).symm
  exact Functor.isoWhiskerLeft J e ≪≫
    (Functor.associator J ((scalarExtension f).mapHomotopyCategory (.down ℕ))
      ((scalarExtension g).mapHomotopyCategory (.down ℕ))).symm

/-- The actual scalar model comparison preserves all original module maps. -/
@[reassoc]
theorem scalarModuleHomotopyCompositionIso_naturality (f : R →+* S) (g : S →+* T)
    {M M' : ModuleCat.{u} R} (k : M ⟶ M') :
    (scalarModuleHomotopyFactory (g.comp f)).map k ≫
        (scalarModuleHomotopyCompositionIso f g).hom.app M' =
      (scalarModuleHomotopyCompositionIso f g).hom.app M ≫
        (iteratedScalarModuleHomotopyFactory f g).map k :=
  (scalarModuleHomotopyCompositionIso f g).hom.naturality k

/-- A supplied genuine projective resolution computes the module scalar-extension model. -/
def scalarModuleProjectiveHomotopyIso (f : R →+* S) {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) :
    (scalarModuleHomotopyFactory f).obj M ≅
      (HomotopyCategory.quotient (ModuleCat.{u} S) (.down ℕ)).obj (scalarInput f Q) := by
  letI := scalarExtension_additive f
  exact Q.isoLeftDerivedToHomotopyCategoryObj (scalarExtension f)

/-- Homology of the actual scalar module model is the genuine S-valued ordinary inner Tor functor. -/
def scalarModuleHomologyNatIso (f : R →+* S) (q : ℕ) :
    scalarModuleHomotopyFactory f ⋙ HomotopyCategory.homologyFunctor (ModuleCat.{u} S) (.down ℕ) q ≅
      innerScalarTor f q := by
  letI := scalarExtension_additive f
  exact Iso.refl _

section Derived

variable [HasDerivedCategory (ModuleCat.{u} S)]

/-- The actual module scalar-extension homotopy model localizes in the supplied derived category. -/
def scalarModuleDerivedFactory (f : R →+* S) :
    ModuleCat.{u} R ⥤ DerivedCategory (ModuleCat.{u} S) :=
  scalarModuleHomotopyFactory f ⋙ chainHomotopyToDerived S

/-- The actual projective complex computes the derived module scalar-extension factory. -/
def scalarModuleProjectiveDerivedIso (f : R →+* S) {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) :
    (scalarModuleDerivedFactory f).obj M ≅
      DerivedCategory.Q.obj ((scalarInput f Q).extend ComplexShape.embeddingDownNat) :=
  (chainHomotopyToDerived S).mapIso (scalarModuleProjectiveHomotopyIso f Q) ≪≫
    (chainHomotopyToDerivedFactors S).app (scalarInput f Q)

/-- Actual derived homology of the module scalar factory is the genuine inner scalar Tor.
Every factor is native projective computation, extension homology or derived homology. -/
def scalarModuleDerivedHomologyIso (f : R →+* S) {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) (-(n : ℤ))).obj
        ((scalarModuleDerivedFactory f).obj M) ≅ (innerScalarTor f n).obj M := by
  letI := scalarExtension_additive f
  exact (DerivedCategory.homologyFunctor (ModuleCat.{u} S) (-(n : ℤ))).mapIso
      (scalarModuleProjectiveDerivedIso f Q) ≪≫
    (extendedDerivedHomologyIso S n).app (scalarInput f Q) ≪≫
      (Q.isoLeftDerivedObj (scalarExtension f) n).symm

end Derived

section DerivedComposition

variable [HasDerivedCategory (ModuleCat.{u} T)]

/-- The actually iterated projective homotopy model localizes over T without a global derived-extension factory. -/
def iteratedScalarModuleDerivedFactory (f : R →+* S) (g : S →+* T) :
    ModuleCat.{u} R ⥤ DerivedCategory (ModuleCat.{u} T) :=
  iteratedScalarModuleHomotopyFactory f g ⋙ chainHomotopyToDerived T

/-- The actual composed and iterated module derived models compare naturally, through native projective models. -/
def scalarModuleDerivedCompositionIso (f : R →+* S) (g : S →+* T) :
    scalarModuleDerivedFactory (g.comp f) ≅ iteratedScalarModuleDerivedFactory f g :=
  Functor.isoWhiskerRight (scalarModuleHomotopyCompositionIso f g) (chainHomotopyToDerived T)

end DerivedComposition

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
