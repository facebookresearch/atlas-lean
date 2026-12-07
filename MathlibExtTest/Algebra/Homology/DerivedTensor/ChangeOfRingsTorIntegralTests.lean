/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.FiveTerm
import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.PrincipalComparison
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Actual nonflat integral change-of-rings Tor and its coefficient maps

Take R=ℤ, S=ℤ/4ℤ, the actual quotient ring map, M=ℤ/2ℤ and N=S. Opposite rings retain
the existing right-module principal quotient convention. The restricted S coefficient is
proved nonflat over R. The actual class 2 modulo 4 is annihilated by 2 and is nonzero;
the existing principal projective resolution therefore gives its nonzero ordinary Tor₁
class. The earned regular-coefficient vertical edge lifts that class to E²₀₁ of the actual
change-of-rings sequence, without a collapse or nonzero-class assumption.

Multiplication by 2 is a nonzero S-linear coefficient map. Actual Tor and E₂ coefficient
naturality prove that it kills the constructed classes. The horizontal positive outer Tor
objects vanish because N is the regular S module, not because S is flat over ℤ.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open ModuleCat.DerivedTensor.ChangeOfRingsTor

namespace MathlibExtTest.DerivedTensor.ChangeOfRingsTorIntegral

private abbrev R := ℤᵐᵒᵖ
private abbrev S := (ZMod 4)ᵐᵒᵖ
private abbrev f : R →+* S := (Int.castRingHom (ZMod 4)).op
private abbrev N : ModuleCat.{0} S := 𝟙_ (ModuleCat.{0} S)
private abbrev M : ModuleCat.{0} R := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private abbrev X : ModuleCat.{0} R := (ModuleCat.restrictScalars f).obj N

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def twoX : X := op (2 : ZMod 4)

private theorem twoX_ne_zero : twoX ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop h)

private theorem two_twoX : (op (2 : ℤ) : R) • twoX = 0 := by
  apply MulOpposite.unop_injective
  decide

private theorem coefficient_not_flat : ¬ Module.Flat R X := by
  intro h
  letI : Module.Flat R X := h
  have hr : IsRegular (op (4 : ℤ) : R) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (4 : ℤ) : R) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (4 : ℤ) : R) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := X) hr
  have hz : (op (4 : ℤ) : R) • (op (1 : ZMod 4) : X) =
      (op (4 : ℤ) : R) • (0 : X) := by
    apply MulOpposite.unop_injective
    decide
  exact (by decide : (1 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop (hi hz))

private def actualKernelClass : ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  ⟨twoX, two_twoX⟩

private theorem actualKernelClass_ne_zero : actualKernelClass ≠ 0 := by
  intro h
  exact twoX_ne_zero (congrArg Subtype.val h)

private def computation : abutment f N M 1 ≅
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  principalAbutmentIso f 2 twoRegular N

private def torXi : abutment f N M 1 := computation.inv.hom actualKernelClass

private theorem computation_torXi : computation.hom.hom torXi = actualKernelClass :=
  ModuleCat.hom_inv_apply computation actualKernelClass

private theorem torXi_ne_zero : torXi ≠ 0 := by
  intro h
  have hc := congrArg computation.hom.hom h
  rw [map_zero] at hc
  exact actualKernelClass_ne_zero (computation_torXi.symm.trans hc)

private def detector : abutment f N M 1 ⟶ X :=
  computation.hom ≫ ModuleCat.DerivedTensor.Principal.annihilatorι ℤ 2 X

private theorem detector_torXi : detector.hom torXi = twoX :=
  congrArg Subtype.val computation_torXi

private def pageComputation : ((spectralSequence f N M).page 2).X (0, 1) ≅
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  secondPageDerivedIso f N M 0 1 ≪≫ regularCoefficientTorOneEdgeIso f M ≪≫ computation

private def pageXi : ((spectralSequence f N M).page 2).X (0, 1) :=
  pageComputation.inv.hom actualKernelClass

private theorem computation_pageXi : pageComputation.hom.hom pageXi = actualKernelClass :=
  ModuleCat.hom_inv_apply pageComputation actualKernelClass

private theorem pageXi_ne_zero : pageXi ≠ 0 := by
  intro h
  have hc := congrArg pageComputation.hom.hom h
  rw [map_zero] at hc
  exact actualKernelClass_ne_zero (computation_pageXi.symm.trans hc)

private theorem vertical_edge_pageXi :
    ((secondPageDerivedIso f N M 0 1).hom ≫ edgeOneIn f N M).hom pageXi = torXi := by
  have hi : Function.Injective computation.hom.hom :=
    (ModuleCat.mono_iff_injective computation.hom).mp inferInstance
  apply hi
  exact computation_pageXi.trans computation_torXi.symm

private def coefficientStep : N ⟶ N := (op (2 : ZMod 4) : S) • (𝟙 N)

private theorem coefficientStep_ne_zero : coefficientStep ≠ 0 := by
  intro h
  have he := ConcreteCategory.congr_hom h (op (1 : ZMod 4) : N)
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop he)

private theorem annihilator_step_zero :
    (ModuleCat.DerivedTensor.Principal.annihilatorMap ℤ 2
      ((ModuleCat.restrictScalars f).map coefficientStep)).hom actualKernelClass = 0 := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  decide

private theorem coefficientStep_kills_torXi :
    (abutmentCoefficientMap f coefficientStep M 1).hom torXi = 0 := by
  have hi : Function.Injective computation.hom.hom :=
    (ModuleCat.mono_iff_injective computation.hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom
    (principalAbutmentIso_coefficient_naturality f 2 twoRegular coefficientStep) torXi
  change computation.hom.hom ((abutmentCoefficientMap f coefficientStep M 1).hom torXi) =
    (ModuleCat.DerivedTensor.Principal.annihilatorMap ℤ 2
      ((ModuleCat.restrictScalars f).map coefficientStep)).hom
        (computation.hom.hom torXi) at h
  rw [computation_torXi, annihilator_step_zero] at h
  exact h.trans computation.hom.hom.map_zero.symm

private theorem pageComputation_coefficient_naturality :
    ((coefficientSequenceMap f coefficientStep M).hom 2).f (0, 1) ≫ pageComputation.hom =
      pageComputation.hom ≫ ModuleCat.DerivedTensor.Principal.annihilatorMap ℤ 2
        ((ModuleCat.restrictScalars f).map coefficientStep) := by
  have h₁ := secondPageDerivedIso_coefficient_naturality f coefficientStep M 0 1
  have h₂ := edgeOneIn_coefficient_naturality f coefficientStep M
  have h₃ := principalAbutmentIso_coefficient_naturality f 2 twoRegular coefficientStep
  change _ ≫ ((secondPageDerivedIso f N M 0 1).hom ≫ edgeOneIn f N M ≫ computation.hom) =
    ((secondPageDerivedIso f N M 0 1).hom ≫ edgeOneIn f N M ≫ computation.hom) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc, h₂,
    Category.assoc, h₃, ← Category.assoc]

private theorem coefficientStep_kills_pageXi :
    (((coefficientSequenceMap f coefficientStep M).hom 2).f (0, 1)).hom pageXi = 0 := by
  have hi : Function.Injective pageComputation.hom.hom :=
    (ModuleCat.mono_iff_injective pageComputation.hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom pageComputation_coefficient_naturality pageXi
  change pageComputation.hom.hom
      ((((coefficientSequenceMap f coefficientStep M).hom 2).f (0, 1)).hom pageXi) =
    (ModuleCat.DerivedTensor.Principal.annihilatorMap ℤ 2
      ((ModuleCat.restrictScalars f).map coefficientStep)).hom
        (pageComputation.hom.hom pageXi) at h
  rw [computation_pageXi, annihilator_step_zero] at h
  exact h.trans pageComputation.hom.hom.map_zero.symm

example : ¬ Module.Flat R X := coefficient_not_flat

example : twoX ≠ 0 := twoX_ne_zero

example : (op (2 : ℤ) : R) • twoX = 0 := two_twoX

example : torXi ≠ 0 := torXi_ne_zero

example : detector.hom torXi = twoX := detector_torXi

example : pageXi ≠ 0 := pageXi_ne_zero

example : ((secondPageDerivedIso f N M 0 1).hom ≫ edgeOneIn f N M).hom pageXi = torXi :=
  vertical_edge_pageXi

example : coefficientStep ≠ 0 := coefficientStep_ne_zero

example : (abutmentCoefficientMap f coefficientStep M 1).hom torXi = 0 :=
  coefficientStep_kills_torXi

example : (((coefficientSequenceMap f coefficientStep M).hom 2).f (0, 1)).hom pageXi = 0 :=
  coefficientStep_kills_pageXi

example (p q : ℕ) :
    IsZero ((outerCoefficientTor f N (p + 1)).obj ((innerScalarTor f q).obj M)) :=
  outerUnitTor_isZero f ((innerScalarTor f q).obj M) p

example : transgression f N M = 0 :=
  (outerUnitTor_isZero f ((innerScalarTor f 0).obj M) 1).eq_of_src _ _

end MathlibExtTest.DerivedTensor.ChangeOfRingsTorIntegral
