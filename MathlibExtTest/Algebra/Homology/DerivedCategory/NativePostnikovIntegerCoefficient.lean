/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovCoefficientAdditive
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovZeroColumn
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Tactic

/-!
# Integer coefficients on actual native Postnikov pages and grades

Place the original integer module in degree zero and use the actual
right-derived identity functor. The native zero-column and single-object
readers identify its original page-two term with the integer module.
The doubled coefficient identity acts as multiplication by two there.
The same actual coefficient acts as multiplication by two on the original
lowest graded quotient. Both maps fail to be epimorphisms; the identity
coefficient retains the identity maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.Preadditive

namespace CategoryTheory.Functor.NativePostnikovIntegerClient

universe w

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]

/-- The original integer module and its native degree-zero input. -/
abbrev integerModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

abbrev integerInput : DerivedCategory.Plus (ModuleCat.{0} ℤ) :=
  (DerivedCategory.Plus.singleFunctor (ModuleCat.{0} ℤ) 0).obj integerModule

/-- The original native page-two object has its earned integer reader. -/
unseal Abelian.SpectralObject.spectralSequence in
def integerPageTwoIso :
    ((nativeRightDerivedPostnikovSpectralSequence (𝟭 (ModuleCat.{0} ℤ)) integerInput).page 2).X
        (0,0) ≅ integerModule :=
  (nativeRightDerivedPostnikovZeroColumnNatIso (𝟭 (ModuleCat.{0} ℤ)) 0).app integerInput ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := ModuleCat.{0} ℤ) 0).app
      integerModule

/-- The original doubled coefficient acts on the actual native page-two object. -/
unseal Abelian.SpectralObject.spectralSequence in
def integerPageTwoDouble :
    ((nativeRightDerivedPostnikovSpectralSequence (𝟭 (ModuleCat.{0} ℤ)) integerInput).page 2).X
        (0,0) ⟶
      ((nativeRightDerivedPostnikovSpectralSequence (𝟭 (ModuleCat.{0} ℤ)) integerInput).page 2).X
        (0,0) :=
  ((nativeRightDerivedPostnikovCoefficientPageNatTrans
    (𝟙 (𝟭 (ModuleCat.{0} ℤ)) + 𝟙 (𝟭 (ModuleCat.{0} ℤ))) 2 (by omega)).app integerInput).f (0,0)

/-- The earned reader retains the actual doubled identity coefficient. -/
unseal Abelian.SpectralObject.spectralSequence in
theorem integerPageTwoDouble_normalized :
    integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom =
      𝟙 integerModule + 𝟙 integerModule := by
  rw [integerPageTwoDouble, nativeRightDerivedPostnikovCoefficientPageTwo_double_id]
  simp only [comp_add, add_comp, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id]

/-- Every original integer is sent to its actual double. -/
theorem integerPageTwoDouble_apply (m : ℤ) :
    (integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom).hom m = m+m := by
  simp only [integerPageTwoDouble_normalized, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply]

/-- In particular, the original generator is sent to two. -/
theorem integerPageTwoDouble_one :
    (integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom).hom (1 : ℤ) = 2 := by
  rw [integerPageTwoDouble_apply]

/-- The actual native page-two coefficient is not an epimorphism. -/
theorem integerPageTwoDouble_not_epi : ¬ Epi integerPageTwoDouble := by
  intro h
  letI := h
  haveI : Epi (integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom) :=
    inferInstance
  have hs := (ModuleCat.epi_iff_surjective
    (integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom)).1 inferInstance
  obtain ⟨m, hm⟩ := hs (1 : ℤ)
  change (integerPageTwoIso.inv ≫ integerPageTwoDouble ≫ integerPageTwoIso.hom).hom m = 1 at hm
  rw [integerPageTwoDouble_apply] at hm
  omega

/-- The original lowest graded quotient has its independently earned
integer reader through the actual lowest edge. -/
def integerLowestGradeIso :
    (nativeRightDerivedPostnikovGradeFunctor (𝟭 (ModuleCat.{0} ℤ)) 0 0).obj integerInput ≅
      integerModule :=
  nativeRightDerivedPostnikovLowestGradeIso (𝟭 (ModuleCat.{0} ℤ)) integerInput 0 ≪≫
    (𝟭 (ModuleCat.{0} ℤ)).rightDerivedZeroIsoSelf.app
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) 0).obj integerInput) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := ModuleCat.{0} ℤ) 0).app
      integerModule

/-- The original doubled coefficient acts on the actual lowest graded quotient. -/
def integerLowestGradeDouble :=
  (nativeRightDerivedPostnikovGradeCoefficient
    (𝟙 (𝟭 (ModuleCat.{0} ℤ)) + 𝟙 (𝟭 (ModuleCat.{0} ℤ))) 0 0).app integerInput

/-- Its independent original graded reader retains multiplication by two. -/
theorem integerLowestGradeDouble_normalized :
    integerLowestGradeIso.inv ≫ integerLowestGradeDouble ≫ integerLowestGradeIso.hom =
      𝟙 integerModule + 𝟙 integerModule := by
  rw [integerLowestGradeDouble, nativeRightDerivedPostnikovGradeCoefficient_double_id]
  simp only [comp_add, add_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- The original graded coefficient sends every integer to its double. -/
theorem integerLowestGradeDouble_apply (m : ℤ) :
    (integerLowestGradeIso.inv ≫ integerLowestGradeDouble ≫ integerLowestGradeIso.hom).hom m =
      m+m := by
  simp only [integerLowestGradeDouble_normalized, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply]

/-- The actual lowest graded coefficient is not an epimorphism. -/
theorem integerLowestGradeDouble_not_epi : ¬ Epi integerLowestGradeDouble := by
  intro h
  letI := h
  haveI : Epi (integerLowestGradeIso.inv ≫ integerLowestGradeDouble ≫ integerLowestGradeIso.hom) :=
    inferInstance
  have hs := (ModuleCat.epi_iff_surjective
    (integerLowestGradeIso.inv ≫ integerLowestGradeDouble ≫ integerLowestGradeIso.hom)).1 inferInstance
  obtain ⟨m, hm⟩ := hs (1 : ℤ)
  change (integerLowestGradeIso.inv ≫ integerLowestGradeDouble ≫ integerLowestGradeIso.hom).hom m = 1 at hm
  rw [integerLowestGradeDouble_apply] at hm
  omega

/-- The original identity coefficient remains the identity on the same grade. -/
theorem integerLowestGradeIdentity :
    (nativeRightDerivedPostnikovGradeCoefficient (𝟙 (𝟭 (ModuleCat.{0} ℤ))) 0 0).app integerInput =
      𝟙 ((nativeRightDerivedPostnikovGradeFunctor (𝟭 (ModuleCat.{0} ℤ)) 0 0).obj integerInput) := by
  simp only [nativeRightDerivedPostnikovGradeCoefficient_id, NatTrans.id_app]

end CategoryTheory.Functor.NativePostnikovIntegerClient
