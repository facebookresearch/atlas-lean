/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactory
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Actual Tor computation for the native module tensor factory

The module factory is constructed from native projective resolutions. Applying native
derived-category homology in degree -n computes the existing n-th left-derived tensor
bifunctor. The comparison uses an actual chosen projective resolution and is natural in
all coefficient maps; no global K-flat replacement model is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor

variable (R : Type u) [CommRing R]

/-- Actual homology of degree-negated extensions is the original nonnegative chain homology. -/
def chainExtensionHomologyIso (n : ℕ) :
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-(n : ℤ)) ≅
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  NatIso.ofComponents
    (fun K => K.extendHomologyIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) from rfl))
    (fun {K L} f => HomologicalComplex.extendHomologyIso_hom_naturality
      f ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) from rfl))

/-- The native projective-derived comparison is natural in coefficients in every degree. -/
def projectiveTorNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    ((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M ≅
      coefficientComplexFamily (ComplexShape.down ℕ) Q.complex ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  NatIso.ofComponents
    (fun N => Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n)
    (fun {N N'} g => by
      change (NatTrans.leftDerived ((curriedTensor (ModuleCat.{u} R)).flip.map g) n).app M ≫
          (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N') n).hom = _
      rw [ProjectiveResolution.leftDerived_app_eq
        ((curriedTensor (ModuleCat.{u} R)).flip.map g) Q n]
      simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id])

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native derived homology of an extended actual chain complex agrees with its original
chain homology, as a natural isomorphism of actual complex functors. -/
def extendedDerivedHomologyIso (n : ℕ) :
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙ DerivedCategory.Q ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ)) ≅
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  Functor.isoWhiskerLeft (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R))
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (-(n : ℤ))) ≪≫
      chainExtensionHomologyIso R n

/-- The homology coefficient functor of the native projective module tensor factory. -/
abbrev moduleFactoryHomology (M : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (moduleDerivedTensorFactory R).obj M ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))

/-- A supplied actual projective resolution computes the factory's whole n-th Tor
coefficient functor. Every isomorphism comes from native projective computation and extension. -/
def moduleFactoryTorNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    moduleFactoryHomology R M n ≅
      ((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M :=
  Functor.isoWhiskerRight (moduleTensorProjectiveComputationIso R Q)
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))) ≪≫
  Functor.isoWhiskerLeft (coefficientComplexFamily (ComplexShape.down ℕ) Q.complex)
    (extendedDerivedHomologyIso R n) ≪≫ (projectiveTorNatIso R Q n).symm

/-- The factory's Tor comparison respects every actual coefficient-module map. -/
theorem moduleFactoryTorNatIso_hom_naturality {M N N' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) (g : N ⟶ N') :
    (moduleFactoryHomology R M n).map g ≫ (moduleFactoryTorNatIso R Q n).hom.app N' =
      (moduleFactoryTorNatIso R Q n).hom.app N ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g :=
  (moduleFactoryTorNatIso R Q n).hom.naturality g

/-- The inverse factory Tor comparison also respects every coefficient map. -/
theorem moduleFactoryTorNatIso_inv_naturality {M N N' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) (g : N ⟶ N') :
    (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g ≫
        (moduleFactoryTorNatIso R Q n).inv.app N' =
      (moduleFactoryTorNatIso R Q n).inv.app N ≫ (moduleFactoryHomology R M n).map g :=
  (moduleFactoryTorNatIso R Q n).inv.naturality g

end ModuleCat.DerivedTensor
