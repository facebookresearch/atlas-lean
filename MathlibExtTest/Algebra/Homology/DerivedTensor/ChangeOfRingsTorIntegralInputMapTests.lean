/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.PrincipalInputTorMaps
import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ModuleEdges
import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.FiveTerm
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integral input maps of the actual change-of-rings Tor sequence

The presentation maps realize inclusion `ℤ/2ℤ → ℤ/4ℤ` by multiplication
by two and reduction in the reverse direction. Their degree-one maps are
respectively identity and multiplication by two. First Tor with the actual
coefficient `ℤ/4ℤ` therefore preserves the representative two under
inclusion and sends the representative one to two under reduction.

The actual chosen CE input comparison carries the nonzero inclusion class
on page two. Its readout uses the proved regular-coefficient edge and the
principal abutment comparison. No nonzero class or page-map compatibility
is an assumption.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite

namespace MathlibExtTest.DerivedTensor.ChangeOfRingsIntegralInput

open ModuleCat.DerivedTensor ModuleCat.DerivedTensor.ChangeOfRingsTor

private abbrev S := ZMod 4
private abbrev coefficient : ModuleCat.{0} S := 𝟙_ (ModuleCat.{0} S)

private def scalarMap : ℤᵐᵒᵖ →+* S where
  toFun x := (x.unop : ZMod 4)
  map_one' := by simp
  map_mul' x y := by
    change ((y.unop * x.unop : ℤ) : ZMod 4) = (x.unop : ZMod 4) * (y.unop : ZMod 4)
    rw [Int.cast_mul, mul_comm]
  map_zero' := by simp
  map_add' x y := by
    change ((x.unop + y.unop : ℤ) : ZMod 4) = _
    exact Int.cast_add _ _

private abbrev NR := (ModuleCat.restrictScalars scalarMap).obj coefficient
private abbrev M₂ := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private abbrev M₄ := ModuleCat.RegularElement.quotient.{0, 0} ℤ 4

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private theorem fourRegular : IsLeftRegular (4 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h

private abbrev inclusion : M₂ ⟶ M₄ := Principal.quotientInclusionMap ℤ 4 2 2 (by decide)
private abbrev reduction : M₄ ⟶ M₂ := Principal.quotientReductionMap ℤ 4 2 2 (by decide)

private def kernel₂ : Principal.annihilator ℤ 2 NR :=
  ⟨(2 : ZMod 4), by change (2 : ZMod 4) * 2 = 0; decide⟩

private def kernel₄Two : Principal.annihilator ℤ 4 NR :=
  ⟨(2 : ZMod 4), by change (4 : ZMod 4) * 2 = 0; decide⟩

private def kernel₄One : Principal.annihilator ℤ 4 NR :=
  ⟨(1 : ZMod 4), by change (4 : ZMod 4) * 1 = 0; decide⟩

private theorem kernel₂_ne_zero : kernel₂ ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val h)

private theorem kernel₄Two_ne_zero : kernel₄Two ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val h)

private theorem coefficient_not_flat : ¬ Module.Flat ℤᵐᵒᵖ NR := by
  intro h
  letI : Module.Flat ℤᵐᵒᵖ NR := h
  have hr : IsRegular (op (4 : ℤ) : ℤᵐᵒᵖ) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (4 : ℤ) : ℤᵐᵒᵖ) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (4 : ℤ) : ℤᵐᵒᵖ) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := NR) hr
  have hz : (op (4 : ℤ) : ℤᵐᵒᵖ) • (1 : NR) = (op (4 : ℤ) : ℤᵐᵒᵖ) • (0 : NR) := by
    change (4 : ZMod 4) * 1 = (4 : ZMod 4) * 0
    decide
  exact (by decide : (1 : ZMod 4) ≠ 0) (hi hz)

private abbrev e₂ := principalAbutmentIso scalarMap 2 twoRegular coefficient
private abbrev e₄ := principalAbutmentIso scalarMap 4 fourRegular coefficient
private def xi₂ : abutment scalarMap coefficient M₂ 1 := e₂.inv.hom kernel₂
private def xi₄Two : abutment scalarMap coefficient M₄ 1 := e₄.inv.hom kernel₄Two
private def xi₄One : abutment scalarMap coefficient M₄ 1 := e₄.inv.hom kernel₄One

private theorem inclusion_kernel_readout :
    (Principal.annihilatorInclusionMap ℤ 4 2 2 (by decide) NR).hom kernel₂ = kernel₄Two := by
  apply Subtype.ext
  rw [Principal.annihilatorInclusionMap_val]
  rfl

private theorem reduction_kernel_readout :
    (Principal.annihilatorReductionMap ℤ 4 2 2 (by decide) NR).hom kernel₄One = kernel₂ := by
  apply Subtype.ext
  change (2 : ZMod 4) * 1 = 2
  decide

private theorem inclusionTor_readout :
    e₄.hom.hom ((moduleTorMap scalarMap coefficient inclusion 1).hom xi₂) = kernel₄Two := by
  have h := principalAbutmentIso_input_inclusion_naturality scalarMap coefficient
    4 2 2 fourRegular twoRegular (by decide)
  have hv := ConcreteCategory.congr_hom h xi₂
  change e₄.hom.hom ((moduleTorMap scalarMap coefficient inclusion 1).hom xi₂) =
    (Principal.annihilatorInclusionMap ℤ 4 2 2 (by decide) NR).hom (e₂.hom.hom xi₂) at hv
  rw [ModuleCat.hom_inv_apply] at hv
  exact hv.trans inclusion_kernel_readout

private theorem reductionTor_readout :
    e₂.hom.hom ((moduleTorMap scalarMap coefficient reduction 1).hom xi₄One) = kernel₂ := by
  have h := principalAbutmentIso_input_reduction_naturality scalarMap coefficient
    4 2 2 fourRegular twoRegular (by decide)
  have hv := ConcreteCategory.congr_hom h xi₄One
  change e₂.hom.hom ((moduleTorMap scalarMap coefficient reduction 1).hom xi₄One) =
    (Principal.annihilatorReductionMap ℤ 4 2 2 (by decide) NR).hom (e₄.hom.hom xi₄One) at hv
  rw [ModuleCat.hom_inv_apply] at hv
  exact hv.trans reduction_kernel_readout

private theorem inclusionTor_class_ne_zero :
    (moduleTorMap scalarMap coefficient inclusion 1).hom xi₂ ≠ 0 := by
  intro h
  have hz := congrArg e₄.hom.hom h
  rw [map_zero] at hz
  exact kernel₄Two_ne_zero (inclusionTor_readout.symm.trans hz)

private theorem inclusion_ne_zero : inclusion ≠ 0 := by
  intro h
  have hz : moduleTorMap scalarMap coefficient inclusion 1 = 0 := by
    simp only [h, moduleTorMap, Functor.map_zero]
  exact inclusionTor_class_ne_zero (ConcreteCategory.congr_hom hz xi₂)

private theorem principalFlat_id_zero (a : ℤ) (ha : a ≠ 0)
    (h : Module.Flat ℤᵐᵒᵖ (ModuleCat.RegularElement.quotient.{0, 0} ℤ a)) :
    (𝟙 (ModuleCat.RegularElement.quotient.{0, 0} ℤ a)) = 0 := by
  letI := h
  have hoa : (op a : ℤᵐᵒᵖ) ≠ 0 := by
    intro hz
    exact ha (congrArg MulOpposite.unop hz)
  have hr : IsRegular (op a : ℤᵐᵒᵖ) :=
    ⟨by intro x y h; exact mul_left_cancel₀ hoa h,
     by intro x y h; exact mul_right_cancel₀ hoa h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := ModuleCat.RegularElement.quotient.{0, 0} ℤ a) hr
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := ConcreteCategory.congr_hom (Principal.quotient_scalarMap_zero ℤ a) x
  change (op a : ℤᵐᵒᵖ) • x = 0 at hx
  exact hi (hx.trans (smul_zero (op a)).symm)

private theorem input_two_not_flat : ¬ Module.Flat ℤᵐᵒᵖ M₂ := by
  intro h
  have hz := principalFlat_id_zero 2 (by decide) h
  have hi : inclusion = 0 := by
    have hs := congrArg (fun q => q ≫ inclusion) hz
    simpa only [Category.id_comp, zero_comp] using hs
  exact inclusion_ne_zero hi

private theorem input_four_not_flat : ¬ Module.Flat ℤᵐᵒᵖ M₄ := by
  intro h
  have hz := principalFlat_id_zero 4 (by decide) h
  have hi : inclusion = 0 := by
    have hs := congrArg (fun q => inclusion ≫ q) hz
    simpa only [Category.comp_id, comp_zero] using hs
  exact inclusion_ne_zero hi

private def pageAbutmentIso (M : ModuleCat.{0} ℤᵐᵒᵖ) :
    ((spectralSequence scalarMap coefficient M).page 2).X (0, 1) ≅
      abutment scalarMap coefficient M 1 :=
  secondPageDerivedIso scalarMap coefficient M 0 1 ≪≫ regularCoefficientTorOneEdgeIso scalarMap M

private def pageXi₂ : ((spectralSequence scalarMap coefficient M₂).page 2).X (0, 1) :=
  (pageAbutmentIso M₂).inv.hom xi₂

private abbrev d := ModuleComparison.choose scalarMap inclusion
private def pageImage : ((spectralSequence scalarMap coefficient M₄).page 2).X (0, 1) :=
  (((moduleSequenceMap d coefficient).hom 2).f (0, 1)).hom pageXi₂

private theorem pageAbutmentIso_input_square :
    (((moduleSequenceMap d coefficient).hom 2).f (0, 1)) ≫ (pageAbutmentIso M₄).hom =
      (pageAbutmentIso M₂).hom ≫ moduleTorMap scalarMap coefficient inclusion 1 := by
  change _ ≫ ((secondPageDerivedIso scalarMap coefficient M₄ 0 1).hom ≫
      edgeOneIn scalarMap coefficient M₄) =
    ((secondPageDerivedIso scalarMap coefficient M₂ 0 1).hom ≫
      edgeOneIn scalarMap coefficient M₂) ≫ _
  rw [← Category.assoc, secondPageDerivedIso_module_naturality,
    Category.assoc, edgeOneIn_module_naturality, ← Category.assoc]

private theorem pageImage_Tor_readout :
    (pageAbutmentIso M₄).hom.hom pageImage =
      (moduleTorMap scalarMap coefficient inclusion 1).hom xi₂ := by
  have h := ConcreteCategory.congr_hom pageAbutmentIso_input_square pageXi₂
  change (pageAbutmentIso M₄).hom.hom pageImage =
    (moduleTorMap scalarMap coefficient inclusion 1).hom ((pageAbutmentIso M₂).hom.hom pageXi₂) at h
  rw [ModuleCat.hom_inv_apply] at h
  exact h

private theorem pageImage_ne_zero : pageImage ≠ 0 := by
  intro h
  have hz := congrArg (pageAbutmentIso M₄).hom.hom h
  rw [map_zero] at hz
  exact inclusionTor_class_ne_zero (pageImage_Tor_readout.symm.trans hz)

example : ¬ Module.Flat ℤᵐᵒᵖ NR := coefficient_not_flat
example : ¬ Module.Flat ℤᵐᵒᵖ M₂ := input_two_not_flat
example : ¬ Module.Flat ℤᵐᵒᵖ M₄ := input_four_not_flat
example : inclusion ≠ 0 := inclusion_ne_zero
example :
    ((Principal.presentationInclusionHom ℤ 4 2 2 fourRegular twoRegular (by decide)).hom).f 1 = 𝟙 _ :=
  Principal.presentationInclusionHom_f_one ℤ 4 2 2 fourRegular twoRegular (by decide)
example : e₄.hom.hom ((moduleTorMap scalarMap coefficient inclusion 1).hom xi₂) = kernel₄Two :=
  inclusionTor_readout
example : e₂.hom.hom ((moduleTorMap scalarMap coefficient reduction 1).hom xi₄One) = kernel₂ :=
  reductionTor_readout
example : pageImage ≠ 0 := pageImage_ne_zero
example : e₄.hom.hom ((pageAbutmentIso M₄).hom.hom pageImage) = kernel₄Two := by
  rw [pageImage_Tor_readout]
  exact inclusionTor_readout

end MathlibExtTest.DerivedTensor.ChangeOfRingsIntegralInput
