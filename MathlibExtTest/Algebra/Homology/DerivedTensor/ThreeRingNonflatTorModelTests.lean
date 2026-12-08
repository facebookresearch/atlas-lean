/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.DerivedTotalModels
import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.PrincipalComparison
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Nonflat integral scalar composition and its actual Tor models

Use the actual maps ℤ→ℤ/4→ℤ/2 and the existing principal projective resolution of ℤ/2.
The integral coefficient modules are proved nonflat. The intermediate Tor₁ class detected
by 2 modulo4 is nonzero, but the ordinary coefficient scalar map sends that representative
to zero modulo2. The compositely extended original projective model nevertheless has its
independently earned nonzero Tor₁ class detected by 1 modulo2.

The actual scalar-composition comparison transports that class to the genuinely iterated
complex. The actual S-stage and T-stage augmentation roofs transport it to their coefficient
totals and preserve the readout. No flatness, nonzero class, desired Tor isomorphism or E2
comparison between the two different intermediate-ring sequences is assumed.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open ModuleCat.DerivedTensor ModuleCat.DerivedTensor.ChangeOfRingsTor
open ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

namespace MathlibExtTest.DerivedTensor.ThreeRingNonflat

private abbrev R := ℤᵐᵒᵖ
private abbrev S := ZMod 4
private abbrev T := ZMod 2
private abbrev NS : ModuleCat.{0} S := 𝟙_ (ModuleCat.{0} S)
private abbrev NT : ModuleCat.{0} T := 𝟙_ (ModuleCat.{0} T)
private abbrev M : ModuleCat.{0} R := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2

private def f : R →+* S where
  toFun x := (x.unop : S)
  map_one' := by simp
  map_mul' x y := by
    change ((y.unop * x.unop : ℤ) : S) = (x.unop : S) * (y.unop : S)
    rw [Int.cast_mul, mul_comm]
  map_zero' := by simp
  map_add' x y := by change ((x.unop + y.unop : ℤ) : S) = _; exact Int.cast_add _ _

private def g : S →+* T := ZMod.castHom (by decide : (2 : ℕ) ∣ 4) T
private abbrev gf : R →+* T := g.comp f
private abbrev XS : ModuleCat.{0} R := (ModuleCat.restrictScalars f).obj NS
private abbrev XT : ModuleCat.{0} R := (ModuleCat.restrictScalars gf).obj NT

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private abbrev Q : ProjectiveResolution M :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular

/-- The actual S-linear scalar coefficient map into the restricted T coefficient. -/
private def coefficientScalarMap : NS ⟶ (ModuleCat.restrictScalars g).obj NT :=
  ModuleCat.ofHom
    { toFun x := g x
      map_add' x y := g.map_add x y
      map_smul' r x := by change g (r * x) = g r * g x; exact g.map_mul r x }

private theorem g_two : g (2 : S) = 0 := by decide
private theorem g_one : g (1 : S) = 1 := g.map_one

private theorem source_not_flat : ¬ Module.Flat R XS := by
  intro h
  letI := h
  have hr : IsRegular (op (4 : ℤ) : R) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (4 : ℤ) : R) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (4 : ℤ) : R) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := XS) hr
  have hz : (op (4 : ℤ) : R) • (1 : S) = (op (4 : ℤ) : R) • (0 : XS) := by decide
  exact (by decide : (1 : S) ≠ 0) (hi hz)

private theorem target_not_flat : ¬ Module.Flat R XT := by
  intro h
  letI := h
  have hr : IsRegular (op (2 : ℤ) : R) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (2 : ℤ) : R) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (2 : ℤ) : R) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := XT) hr
  have hz : (op (2 : ℤ) : R) • (1 : T) = (op (2 : ℤ) : R) • (0 : XT) := by decide
  exact (by decide : (1 : T) ≠ 0) (hi hz)

private def sourceKernel : Principal.annihilator ℤ 2 XS := ⟨(2 : S), by decide⟩
private def targetKernel : Principal.annihilator ℤ 2 XT := ⟨(1 : T), by decide⟩

private theorem sourceKernel_ne_zero : sourceKernel ≠ 0 := by
  intro h
  exact (by decide : (2 : S) ≠ 0) (congrArg Subtype.val h)

private theorem targetKernel_ne_zero : targetKernel ≠ 0 := by
  intro h
  exact (by decide : (1 : T) ≠ 0) (congrArg Subtype.val h)

private def sourceTorIso : abutment f NS M 1 ≅ Principal.annihilator ℤ 2 XS :=
  principalAbutmentIso f 2 twoRegular NS

private def targetTorIso : abutment gf NT M 1 ≅ Principal.annihilator ℤ 2 XT :=
  principalAbutmentIso gf 2 twoRegular NT

private def sourceXi : abutment f NS M 1 := sourceTorIso.inv.hom sourceKernel
private def targetXi : abutment gf NT M 1 := targetTorIso.inv.hom targetKernel

private theorem sourceXi_ne_zero : sourceXi ≠ 0 := by
  intro h
  have hd := congrArg sourceTorIso.hom.hom h
  rw [ModuleCat.hom_inv_apply, map_zero] at hd
  exact sourceKernel_ne_zero hd

private theorem targetXi_ne_zero : targetXi ≠ 0 := by
  intro h
  have hd := congrArg targetTorIso.hom.hom h
  rw [ModuleCat.hom_inv_apply, map_zero] at hd
  exact targetKernel_ne_zero hd

private theorem intermediate_annihilator_map_zero :
    (Principal.annihilatorMap ℤ 2 ((ModuleCat.restrictScalars f).map coefficientScalarMap)).hom
      sourceKernel = 0 := by
  apply Subtype.ext
  exact g_two

private theorem ordinary_scalar_map_kills_sourceXi :
    (abutmentCoefficientMap f coefficientScalarMap M 1).hom sourceXi = 0 := by
  let e := principalAbutmentIso f 2 twoRegular ((ModuleCat.restrictScalars g).obj NT)
  have hi : Function.Injective e.hom.hom := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom
    (principalAbutmentIso_coefficient_naturality f 2 twoRegular coefficientScalarMap) sourceXi
  change e.hom.hom ((abutmentCoefficientMap f coefficientScalarMap M 1).hom sourceXi) =
    (Principal.annihilatorMap ℤ 2 ((ModuleCat.restrictScalars f).map coefficientScalarMap)).hom
      (sourceTorIso.hom.hom sourceXi) at h
  rw [ModuleCat.hom_inv_apply, intermediate_annihilator_map_zero] at h
  exact h.trans e.hom.hom.map_zero.symm

private def commonReadout : (commonTensorComplex f g NT Q).homology 1 ≅
    Principal.annihilator ℤ 2 XT := commonTensorTorIso f g NT Q 1 ≪≫ targetTorIso
private def commonXi : (commonTensorComplex f g NT Q).homology 1 :=
  commonReadout.inv.hom targetKernel

private theorem commonXi_ne_zero : commonXi ≠ 0 := by
  intro h
  have hd := congrArg commonReadout.hom.hom h
  rw [ModuleCat.hom_inv_apply, map_zero] at hd
  exact targetKernel_ne_zero hd

private def iteratedXi : (iteratedTensorComplex f g NT Q).homology 1 :=
  (HomologicalComplex.homologyMap (commonToIteratedIso f g NT Q).hom 1).hom commonXi

private def iteratedReadout : (iteratedTensorComplex f g NT Q).homology 1 ≅
    Principal.annihilator ℤ 2 XT := iteratedTensorTorIso f g NT Q 1 ≪≫ targetTorIso

private theorem iteratedXi_readout : iteratedReadout.hom.hom iteratedXi = targetKernel := by
  change ((HomologicalComplex.homologyMapIso (commonToIteratedIso f g NT Q) 1).inv ≫
    commonReadout.hom).hom
      ((HomologicalComplex.homologyMapIso (commonToIteratedIso f g NT Q) 1).hom.hom commonXi) = _
  rw [ModuleCat.inv_hom_apply]
  exact ModuleCat.hom_inv_apply commonReadout targetKernel

private theorem iteratedXi_ne_zero : iteratedXi ≠ 0 := by
  intro h
  have hd := congrArg iteratedReadout.hom.hom h
  rw [map_zero] at hd
  exact targetKernel_ne_zero (iteratedXi_readout.symm.trans hd)

private def stageReadout : (stageTotal f g NT Q).homology 1 ≅ Principal.annihilator ℤ 2 XT :=
  stageHomologyTorIso f g NT Q 1 ≪≫ targetTorIso
private def stageXi : (stageTotal f g NT Q).homology 1 := stageReadout.inv.hom targetKernel
private def targetReadout : (targetTotal f g NT Q).homology 1 ≅ Principal.annihilator ℤ 2 XT :=
  targetHomologyTorIso f g NT Q 1 ≪≫ targetTorIso
private def targetModelXi : (targetTotal f g NT Q).homology 1 :=
  (stageToTargetHomologyIso f g NT Q 1).hom.hom stageXi

private theorem stageXi_ne_zero : stageXi ≠ 0 := by
  intro h
  have hd := congrArg stageReadout.hom.hom h
  rw [ModuleCat.hom_inv_apply, map_zero] at hd
  exact targetKernel_ne_zero hd

private theorem targetModelXi_readout : targetReadout.hom.hom targetModelXi = targetKernel := by
  have hTor := ConcreteCategory.congr_hom
    (stageToTargetHomologyIso_Tor f g NT Q 1) stageXi
  have h := congrArg targetTorIso.hom.hom hTor
  change targetReadout.hom.hom targetModelXi = stageReadout.hom.hom stageXi at h
  exact h.trans (ModuleCat.hom_inv_apply stageReadout targetKernel)

example : ¬ Module.Flat R XS := source_not_flat
example : ¬ Module.Flat R XT := target_not_flat
example : sourceXi ≠ 0 := sourceXi_ne_zero
example : g (2 : S) = 0 := g_two
example : (abutmentCoefficientMap f coefficientScalarMap M 1).hom sourceXi = 0 :=
  ordinary_scalar_map_kills_sourceXi
example : targetXi ≠ 0 := targetXi_ne_zero
example : commonXi ≠ 0 := commonXi_ne_zero
example : iteratedReadout.hom.hom iteratedXi = targetKernel := iteratedXi_readout
example : iteratedXi ≠ 0 := iteratedXi_ne_zero
example : stageXi ≠ 0 := stageXi_ne_zero
example : targetReadout.hom.hom targetModelXi = targetKernel := targetModelXi_readout

section ActualDerivedScalarModel

variable [HasDerivedCategory (ModuleCat.{0} T)]

private def derivedScalarReadout :
    (ModuleCat.restrictScalars gf).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) (-1)).obj
        ((scalarModuleDerivedFactory gf).obj M)) ≅ Principal.annihilator ℤ 2 XT :=
  (ModuleCat.restrictScalars gf).mapIso (scalarModuleDerivedHomologyIso gf Q 1) ≪≫
    (innerScalarTorUnderlyingIso gf 1).app M ≪≫ targetTorIso

private def derivedScalarXi :
    (ModuleCat.restrictScalars gf).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) (-1)).obj
        ((scalarModuleDerivedFactory gf).obj M)) :=
  derivedScalarReadout.inv.hom targetKernel

private theorem derivedScalarXi_ne_zero : derivedScalarXi ≠ 0 := by
  intro h
  have hd := congrArg derivedScalarReadout.hom.hom h
  rw [ModuleCat.hom_inv_apply, map_zero] at hd
  exact targetKernel_ne_zero hd

private def derivedIteratedComparison :
    (ModuleCat.restrictScalars gf).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) (-1)).obj
        ((scalarModuleDerivedFactory gf).obj M)) ≅
    (ModuleCat.restrictScalars gf).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) (-1)).obj
        ((iteratedScalarModuleDerivedFactory f g).obj M)) :=
  (ModuleCat.restrictScalars gf).mapIso
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) (-1)).mapIso
      ((scalarModuleDerivedCompositionIso f g).app M))

private def derivedIteratedXi := derivedIteratedComparison.hom.hom derivedScalarXi
private def derivedIteratedReadout := derivedIteratedComparison.symm ≪≫ derivedScalarReadout

private theorem derivedIteratedXi_readout : derivedIteratedReadout.hom.hom derivedIteratedXi = targetKernel := by
  change (derivedIteratedComparison.inv ≫ derivedScalarReadout.hom).hom
    (derivedIteratedComparison.hom.hom derivedScalarXi) = _
  rw [ModuleCat.inv_hom_apply]
  exact ModuleCat.hom_inv_apply derivedScalarReadout targetKernel

private theorem derivedIteratedXi_ne_zero : derivedIteratedXi ≠ 0 := by
  intro h
  have hd := congrArg derivedIteratedReadout.hom.hom h
  rw [map_zero] at hd
  exact targetKernel_ne_zero (derivedIteratedXi_readout.symm.trans hd)

example : derivedScalarXi ≠ 0 := derivedScalarXi_ne_zero
example : derivedIteratedReadout.hom.hom derivedIteratedXi = targetKernel := derivedIteratedXi_readout
example : derivedIteratedXi ≠ 0 := derivedIteratedXi_ne_zero

end ActualDerivedScalarModel

end MathlibExtTest.DerivedTensor.ThreeRingNonflat
