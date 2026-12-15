/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientAdditive
public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryJoint
public import MathlibExtTest.Algebra.Homology.DerivedCategory.NativePostnikovIntegerCoefficient
import Mathlib.Tactic

/-!
# Native ordinary coefficients on the original integer Postnikov client

The published original integer input and page-two map are retained.
The new ordinary singleton coefficient law reads that actual page map as
the native ordinary right-derived coefficient transformation. Its integer
reader agrees with the original reader, and coefficient doubling and
original-input doubling have the same actual page action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.Preadditive
open CategoryTheory.Functor
open CategoryTheory.Functor.NativePostnikovIntegerClient

namespace MathlibExtTest.NativeOrdinaryPostnikovInteger

universe w
variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]

abbrev F := 𝟭 (ModuleCat.{0} ℤ)

/-- The native ordinary degree-zero value on the original homology object. -/
abbrev ordinaryObject :=
  (F.rightDerived 0).obj ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) 0).obj integerInput)

/-- The original page-two ordinary reader, on the same original input. -/
def ordinaryReader :
    ((nativeRightDerivedPostnikovSpectralSequence F integerInput).page 2).X (0,0) ≅ ordinaryObject :=
  nativeRightDerivedPostnikovOrdinaryE2Iso F integerInput 0 0

/-- The native ordinary value has its actual integer reader. -/
def ordinaryIntegerIso : ordinaryObject ≅ integerModule :=
  F.rightDerivedZeroIsoSelf.app
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) 0).obj integerInput) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := ModuleCat.{0} ℤ) 0).app integerModule

/-- The original doubled coefficient gives the native ordinary derived map. -/
def ordinaryDouble : ordinaryObject ⟶ ordinaryObject :=
  (NatTrans.rightDerived (𝟙 F + 𝟙 F) 0).app
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) 0).obj integerInput)

unseal Abelian.SpectralObject.spectralSequence in
/-- The ordinary reader agrees with the original published integer reader. -/
theorem original_integer_reader_conserved :
    ordinaryReader ≪≫ ordinaryIntegerIso = integerPageTwoIso := by
  apply Iso.ext
  simp only [ordinaryReader, ordinaryIntegerIso, integerPageTwoIso,
    nativeRightDerivedPostnikovZeroColumnNatIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    nativeRightDerivedPostnikovOrdinaryE2NatIso_app, Category.assoc]

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual published page-two map is the native ordinary coefficient map. -/
@[reassoc]
theorem original_page_double_native_ordinary :
    integerPageTwoDouble ≫ ordinaryReader.hom = ordinaryReader.hom ≫ ordinaryDouble := by
  simpa only [integerPageTwoDouble, ordinaryReader, ordinaryDouble] using
    nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient
      (𝟙 F + 𝟙 F) integerInput 0 0

/-- The native ordinary coefficient map retains multiplication by two. -/
theorem ordinaryDouble_normalized :
    ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom =
      𝟙 integerModule + 𝟙 integerModule := by
  simp only [ordinaryDouble, NatTrans.ordinaryRightDerivedCoefficient_double_id,
    NatTrans.add_app, NatTrans.id_app, comp_add, add_comp,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- The original integer generator is sent to two by the native ordinary map. -/
theorem ordinaryDouble_one :
    (ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom).hom (1 : ℤ) = 2 := by
  simp only [ordinaryDouble_normalized, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply]

/-- Both original native readers retain the same original integer action. -/
theorem original_generator_action_conserved :
    integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom =
      ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom := by
  rw [integerPageTwoDouble_normalized, ordinaryDouble_normalized]

unseal Abelian.SpectralObject.spectralSequence in
/-- Coefficient doubling and original-input doubling have the same actual page action. -/
theorem original_page_coefficient_eq_input_double :
    integerPageTwoDouble =
      ((nativeRightDerivedPostnikovPageFunctor F 2 (by omega)).map
        (𝟙 integerInput + 𝟙 integerInput)).f (0,0) := by
  apply (cancel_mono ordinaryReader.hom).1
  rw [original_page_double_native_ordinary]
  have hu := nativeRightDerivedPostnikovOrdinaryE2Iso_naturality
    (F := F) (𝟙 integerInput + 𝟙 integerInput) 0 0
  simpa only [ordinaryReader, ordinaryDouble, NatTrans.ordinaryRightDerivedCoefficient_double_id,
    NatTrans.add_app, NatTrans.id_app, Functor.map_add, Functor.map_id] using hu.symm

/-- The native ordinary coefficient acts on the actual doubled original Hom object. -/
theorem ordinaryDouble_original_input :
    ordinaryDouble = (F.rightDerived 0).map
      (𝟙 ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) 0).obj integerInput) +
       𝟙 ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) 0).obj integerInput)) :=
  NatTrans.ordinaryRightDerivedCoefficient_double_input F 0 _

/-- The actual native ordinary coefficient is not an epimorphism. -/
theorem ordinaryDouble_not_epi : ¬ Epi ordinaryDouble := by
  intro h
  letI := h
  haveI : Epi (ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom) := inferInstance
  have hs := (ModuleCat.epi_iff_surjective
    (ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom)).1 inferInstance
  obtain ⟨m, hm⟩ := hs (1 : ℤ)
  change (ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom).hom m = 1 at hm
  have he : (ordinaryIntegerIso.inv ≫ ordinaryDouble ≫ ordinaryIntegerIso.hom).hom m = m+m := by
    simp only [ordinaryDouble_normalized, ModuleCat.hom_add, ModuleCat.hom_id,
      LinearMap.add_apply, LinearMap.id_apply]
  rw [he] at hm
  omega

end MathlibExtTest.NativeOrdinaryPostnikovInteger
