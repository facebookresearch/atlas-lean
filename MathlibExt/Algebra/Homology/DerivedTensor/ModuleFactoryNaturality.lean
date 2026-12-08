/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.MapExtension
public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactoryHomology

/-!
# Maps and projective computations for the module tensor factory

The native factory is functorial in both modules. A map of actual projective resolutions
computes its object map whenever it commutes with their degree-zero augmentations. The
comparison uses native derived lifting, so the map may be any such lift rather than a
particular choice. Coefficient maps remain the original coefficientwise tensor maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- An actual complex map induces the whole natural family of coefficientwise tensor maps. -/
def coefficientComplexMap {I : Type*} {c : ComplexShape I}
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L) :
    coefficientComplexFamily c K ⟶ coefficientComplexFamily c L where
  app N := (((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c).map φ
  naturality {N N'} g :=
    ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map g) c).
      naturality φ).symm

/-- The coefficient family map is the actual tensor map in every degree. -/
theorem coefficientComplexMap_app_f {I : Type*} {c : ComplexShape I}
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L)
    (N : ModuleCat.{u} R) (i : I) :
    ((coefficientComplexMap φ).app N).f i = φ.f i ▷ N := rfl

/-- Applying the actual native projective-derived functor computes a module map by any
compatible actual projective lift. The comparison is already in the homotopy category. -/
theorem moduleTensorProjectiveHomotopyIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) (N : ModuleCat.{u} R) :
    ((moduleTensorHomotopyFactory R).map f).app N ≫
        (moduleTensorProjectiveHomotopyIso R Q').hom.app N =
      (moduleTensorProjectiveHomotopyIso R Q).hom.app N ≫
        (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℕ)).map
          ((coefficientComplexMap φ).app N) :=
  ProjectiveResolution.isoLeftDerivedToHomotopyCategoryObj_hom_naturality
    f Q Q' φ comm ((curriedTensor (ModuleCat.{u} R)).flip.obj N)

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- A module map is computed by every compatible actual projective lift after extension
and native derived localization. The output is the original coefficientwise lift. -/
theorem moduleTensorProjectiveComputationIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) (N : ModuleCat.{u} R) :
    ((moduleDerivedTensorFactory R).map f).app N ≫
        (moduleTensorProjectiveComputationIso R Q').hom.app N =
      (moduleTensorProjectiveComputationIso R Q).hom.app N ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap
          ((coefficientComplexMap φ).app N) ComplexShape.embeddingDownNat) := by
  let E := chainHomotopyToDerived R
  let ψ := (coefficientComplexMap φ).app N
  have h := moduleTensorProjectiveHomotopyIso_object_naturality f Q Q' φ comm N
  change E.map (((moduleTensorHomotopyFactory R).map f).app N) ≫
      (E.map ((moduleTensorProjectiveHomotopyIso R Q').hom.app N) ≫
        (chainHomotopyToDerivedFactors R).hom.app _) =
    (E.map ((moduleTensorProjectiveHomotopyIso R Q).hom.app N) ≫
      (chainHomotopyToDerivedFactors R).hom.app _) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    (chainHomotopyToDerivedFactors R).hom.naturality ψ, ← Category.assoc]

/-- The chosen native projective lift is in particular a valid computation of the actual
module map. Its compatibility is native projective lifting, not an extra hypothesis. -/
theorem moduleTensorProjectiveComputationIso_native_lift
    {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    ((moduleDerivedTensorFactory R).map f).app N ≫
        (moduleTensorProjectiveComputationIso R (projectiveResolution M')).hom.app N =
      (moduleTensorProjectiveComputationIso R (projectiveResolution M)).hom.app N ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap
          ((coefficientComplexMap
            (ProjectiveResolution.lift f (projectiveResolution M)
              (projectiveResolution M'))).app N) ComplexShape.embeddingDownNat) :=
  moduleTensorProjectiveComputationIso_object_naturality f _ _ _
    (ProjectiveResolution.lift_commutes_zero f _ _) N

/-- Object and coefficient maps commute in the actual module tensor bifunctor. -/
theorem moduleDerivedTensorFactory_mixed_naturality
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') :
    ((moduleDerivedTensorFactory R).obj M).map g ≫
        ((moduleDerivedTensorFactory R).map f).app N' =
      ((moduleDerivedTensorFactory R).map f).app N ≫
        ((moduleDerivedTensorFactory R).obj M').map g :=
  ((moduleDerivedTensorFactory R).map f).naturality g

/-- The actual Tor calculation for a projective lift respects the original module map. -/
theorem projectiveTorNatIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) (n : ℕ) (N : ModuleCat.{u} R) :
    (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N ≫
        (projectiveTorNatIso R Q' n).hom.app N =
      (projectiveTorNatIso R Q n).hom.app N ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).map
          ((coefficientComplexMap φ).app N) :=
  ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    f Q Q' φ comm ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n

end ModuleCat.DerivedTensor
