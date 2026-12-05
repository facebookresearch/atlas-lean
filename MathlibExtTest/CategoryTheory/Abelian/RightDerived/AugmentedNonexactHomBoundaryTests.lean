/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPrecompositionCoherence
public import MathlibExtTest.CategoryTheory.Abelian.RightDerived.HomZ3PositiveFixture

/-!
# Augmented boundaries for a non-exact Hom coefficient

The fixed coefficient `Hom_ℤ(ℤ/3,-)` sends the nonsplit integer row to a row
that is not short exact. The actual injective horseshoe still gives a split
row in every degree. Its degree-zero coaugmentation cycle has a degree-one
boundary whose canonical augmented value is the nonzero quotient-identity
boundary. The actual coefficient map twice changes this value.

The integer row and its derived boundary are the retained public
`HomZ3PositiveFixture`; the new seed is constructed in the horseshoe cohomology.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open HomZ3PositiveFixture

namespace MathlibExtTest.AugmentedNonexactHomBoundary

private def H : RightDerived.HorseshoeData S shortExact :=
  RightDerived.HorseshoeData.ofEndpoints S shortExact
    (injectiveResolution Z) (injectiveResolution Q)

private def quotientCycleClass :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.res₃.cocomplex).homology 0 :=
  (H.res₃.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom)
    (show F.obj Q from 𝟙 Q)

private def actualDegreeOneBoundary :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.res₁.cocomplex).homology 1 :=
  (H.mapped_shortExact F).δ 0 1 rfl quotientCycleClass

private theorem quotientCycleClass_value :
    F.augmentedResolutionToRightDerivedHom H.res₃.cocomplex H.res₃.ι 0
      quotientCycleClass = quotientIdentityClass := by
  have hc : F.augmentedResolutionToRightDerivedHom H.res₃.cocomplex H.res₃.ι 0 =
      (H.res₃.isoRightDerivedObj F 0).inv := by
    have h := F.augmentedResolutionToRightDerivedHom_eq_of_injectiveTarget
      H.res₃.cocomplex H.res₃.ι H.res₃ (𝟙 H.res₃.cocomplex)
      (by simp only [Category.comp_id]) 0
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
      Category.id_comp] using h
  have hv := ConcreteCategory.congr_hom (H.res₃.toRightDerivedZero_eq F)
    (show F.obj Q from 𝟙 Q)
  change quotientIdentityClass = (H.res₃.isoRightDerivedObj F 0).inv quotientCycleClass at hv
  rw [hc]
  exact hv.symm

private theorem degreeOneBoundary_value :
    F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1
      actualDegreeOneBoundary = rawClass := by
  have h₁ : QuasiIso H.res₁.ι := H.res₁.quasiIso
  have h₂ : QuasiIso H.res₂.ι := H.res₂.quasiIso
  have h₃ : QuasiIso H.res₃.ι := H.res₃.quasiIso
  have h : (H.mapped_shortExact F).δ 0 1 rfl ≫
        F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1 =
      F.augmentedResolutionToRightDerivedHom H.res₃.cocomplex H.res₃.ι 0 ≫
        (F.rightDerivedConnecting 0).app ⟨S, shortExact⟩ :=
    @Functor.augmentedResolutionToRightDerivedHom_connecting C _ _ _ _ _ _ F _
      S shortExact (ShortComplex.mk H.φf H.φg H.w)
      H.res₁.ι H.res₂.ι H.res₃.ι h₁ h₂ h₃ H.lift_f H.lift_g (H.mapped_shortExact F) 0
  have hv := ConcreteCategory.congr_hom h quotientCycleClass
  change F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1
      actualDegreeOneBoundary =
    boundary (F.augmentedResolutionToRightDerivedHom H.res₃.cocomplex H.res₃.ι 0
      quotientCycleClass) at hv
  rw [quotientCycleClass_value] at hv
  exact hv

private def twiceBoundary :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.res₁.cocomplex).homology 1 :=
  HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex twice (ComplexShape.up ℕ)).app H.res₁.cocomplex) 1
    actualDegreeOneBoundary

private theorem twiceBoundary_value :
    F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1 twiceBoundary =
      (2 : ℕ) • rawClass := by
  have h := Functor.augmentedResolutionToRightDerivedHom_naturality_functor twice
    H.res₁.cocomplex H.res₁.ι 1
  have hv := ConcreteCategory.congr_hom h actualDegreeOneBoundary
  change F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1 twiceBoundary =
    (NatTrans.rightDerived twice 1).app Z
      (F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1
        actualDegreeOneBoundary) at hv
  rw [degreeOneBoundary_value, derived_twice_value] at hv
  exact hv

example : ¬ (S.map F).ShortExact := by
  intro hS
  letI : Epi (S.map F).g := hS.epi_g
  have hg : (S.map F).g = 0 := homFunctor_integer_isZero.eq_of_src _ _
  have hi : 𝟙 (F.obj Q) = 0 := (cancel_epi (S.map F).g).1 (by
    rw [hg]
    simp only [zero_comp])
  have hid : (𝟙 Q : Q ⟶ Q) = 0 :=
    ConcreteCategory.congr_hom hi (show F.obj Q from 𝟙 Q)
  have hone := ConcreteCategory.congr_hom hid (1 : ZMod 3)
  exact (by decide : (1 : ZMod 3) ≠ 0) hone

example : F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1
    actualDegreeOneBoundary = rawClass := degreeOneBoundary_value

example : actualDegreeOneBoundary ≠ 0 := by
  intro hzero
  have h := degreeOneBoundary_value
  rw [hzero, (F.augmentedResolutionToRightDerivedHom
    H.res₁.cocomplex H.res₁.ι 1).hom.map_zero] at h
  exact rawClass_ne_zero h.symm

example : F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1 twiceBoundary ≠
    F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1
      actualDegreeOneBoundary := by
  rw [twiceBoundary_value, degreeOneBoundary_value]
  exact twice_rawClass_ne_self

example : (rightDerivedPrecompHomOfPreservesHomology (𝟭 C) F 1).app Z
      (F.augmentedResolutionToRightDerivedHom H.res₁.cocomplex H.res₁.ι 1
        actualDegreeOneBoundary) = rawClass := by
  rw [rightDerivedPrecompHomOfPreservesHomology_id F 1]
  exact degreeOneBoundary_value

end MathlibExtTest.AugmentedNonexactHomBoundary
