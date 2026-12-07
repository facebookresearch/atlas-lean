/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyNaturality
import MathlibExt.Algebra.Homology.CartanEilenberg.MappedAugmentationNaturality
import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CartanEilenbergModel
import MathlibExt.Algebra.Homology.PartialTotalSecondPageNaturality
import Mathlib.Data.ZMod.Basic

/-!
# An actual input map for the change-of-rings CE comparison

The nonzero quotient map from integers to integers modulo two is lifted
through the native projective resolutions. Extending scalars along
`ℤ → ℤ/4ℤ` and comparing the resulting CE models gives the actual input
map of the coefficient bicomplex. Its row-resolution augmentation and
mapped-total augmentation retain the original quotient map.

The page-two chart is natural for this same bicomplex map. No spectral
page comparison or augmentation square is supplied as a premise.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace MathlibExtTest.CartanEilenberg.ChangeOfRingsInputMap

open ModuleCat.DerivedTensor.ChangeOfRingsTor

private abbrev S := ZMod 4
private abbrev scalarMap : ℤ →+* S := Int.castRingHom S
private abbrev coefficient : ModuleCat.{0} S := ModuleCat.of S S
private abbrev sourceModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev targetModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

private def quotientMap : sourceModule ⟶ targetModule :=
  ModuleCat.ofHom
    { toFun := fun z => (z : ZMod 2)
      map_add' := fun x y => Int.cast_add x y
      map_smul' := fun n x => (Int.castAddHom (ZMod 2)).map_zsmul x n }

private theorem quotientMap_ne_zero : quotientMap ≠ 0 := by
  intro h
  have h1 := ConcreteCategory.congr_hom h (1 : sourceModule)
  have hz : (1 : ZMod 2) = 0 := by simpa [quotientMap] using h1
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

private def inputComplexMap :
    extendedResolution scalarMap sourceModule ⟶
      extendedResolution scalarMap targetModule := by
  letI := scalarExtension_additive scalarMap
  exact ((scalarExtension scalarMap).mapHomologicalComplex (.down ℕ)).map
    (ProjectiveResolution.lift quotientMap
      (projectiveResolution sourceModule) (projectiveResolution targetModule))

private def inputComparison :
    HomologicalComplex.CartanEilenbergResolution.Hom
      (cartanEilenbergModel scalarMap sourceModule)
      (cartanEilenbergModel scalarMap targetModule) inputComplexMap :=
  (HomologicalComplex.CartanEilenbergResolution.nonempty_hom _ _ inputComplexMap).some

private def inputBicomplexMap :
    coefficientBicomplex scalarMap coefficient sourceModule ⟶
      coefficientBicomplex scalarMap coefficient targetModule :=
  (((coefficientTensor scalarMap coefficient).mapHomologicalComplex (.down ℕ)).
    mapHomologicalComplex (.down ℕ)).map inputComparison.bicomplexHom

example : quotientMap ≠ 0 := quotientMap_ne_zero

example (q : ℕ) :
    ProjectiveResolution.Hom
      ((cartanEilenbergModel scalarMap sourceModule).cartanEilenbergVerticalHomologyResolution q)
      ((cartanEilenbergModel scalarMap targetModule).cartanEilenbergVerticalHomologyResolution q)
      (HomologicalComplex.homologyMap inputComplexMap q) :=
  inputComparison.verticalHomologyResolutionHom q

example :
    total.map inputBicomplexMap (.down ℕ) ≫
        (cartanEilenbergModel scalarMap targetModule).mappedTotalAugmentation
          (coefficientTensor scalarMap coefficient) =
      (cartanEilenbergModel scalarMap sourceModule).mappedTotalAugmentation
          (coefficientTensor scalarMap coefficient) ≫
        ((coefficientTensor scalarMap coefficient).mapHomologicalComplex (.down ℕ)).map
          inputComplexMap :=
  inputComparison.mappedTotalAugmentation_naturality (coefficientTensor scalarMap coefficient)

example (p q : ℕ) :
    ((partialTotalSpectralSequenceMap inputBicomplexMap).hom 2).f (p, q) ≫
        ((coefficientBicomplex scalarMap coefficient targetModule).
          partialTotalSecondPageVerticalHomologyIso p q).hom =
      ((coefficientBicomplex scalarMap coefficient sourceModule).
          partialTotalSecondPageVerticalHomologyIso p q).hom ≫
        HomologicalComplex.homologyMap (verticalHomologyComplexMap inputBicomplexMap q) p :=
  partialTotalSecondPageVerticalHomologyIso_naturality inputBicomplexMap p q

end MathlibExtTest.CartanEilenberg.ChangeOfRingsInputMap
