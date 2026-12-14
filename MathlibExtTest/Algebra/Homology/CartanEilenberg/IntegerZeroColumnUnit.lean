/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero integer coefficient unit on the actual CE second page

For a supplied genuine CE record of the single complex on `ℤ/4`, the native
injective-resolution unit produces a degree-zero derived class before the
CE reader is applied. The independently constructed coefficient map on the
native spectral sequence multiplies its readout by the chosen integer.
Multiplication by two is nonzero, and applying it twice has zero readout.
No canonical CE constructor, finite-column bound, or output isomorphism is
assumed in this fixture; the resolution `Q` is the actual input record.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open HomologicalComplex₂.ResolutionProductTailCoefficient

namespace MathlibExtTest.CartanEilenberg.IntegerZeroColumnUnit

private theorem rightDerived_scalar_id_app {C D : Type*} [Category* C] [Abelian C]
    [HasInjectiveResolutions C] [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (z : ℤ) (n : ℕ) (X : C) :
    (NatTrans.rightDerived (z • 𝟙 F) n).app X = z • 𝟙 ((F.rightDerived n).obj X) := by
  let P := injectiveResolution X
  have h : (NatTrans.mapHomologicalComplex (z • 𝟙 F) (.up ℕ)).app P.cocomplex =
      z • 𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj P.cocomplex) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  rw [P.rightDerived_app_eq (z • 𝟙 F) n, h]
  simp only [Functor.map_zsmul, Functor.map_id, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp, Iso.hom_inv_id]

/-- The independent coefficient object has a literal nonzero element one. -/
def coefficient : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 4)

/-- The input is the actual native single complex, not a decoded page model. -/
def complex : CochainComplex (ModuleCat ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat ℤ) (.up ℤ) 0).obj coefficient

variable (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt complex)
  [((𝟭 (ModuleCat ℤ)).op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

local notation "F" => (𝟭 (ModuleCat ℤ))
local notation "S" => (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence

/-- The original single-cycle projection defines the input homology class. -/
def inputClass : coefficient ⟶ complex.homology 0 :=
  (singleObjCyclesSelfIso (.up ℤ) 0 coefficient).inv ≫ complex.homologyπ 0

/-- The class is formed from a native injective-resolution cycle and its
homology projection, then computed on the given CE page. -/
def nativeUnitInput : complex.homology 0 ⟶ (S.page 2).X (0, 0) := by
  let P := injectiveResolution (complex.homology 0)
  let I := (F.mapHomologicalComplex (.up ℕ)).obj P.cocomplex
  exact P.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ I).hom ≫
    (P.isoRightDerivedObj F 0).inv ≫ (Q.secondFamilyPageTwoDerivedIso F 0 0).inv

/-- The native unit recovers the ordinary degree-zero unit under the actual CE comparison. -/
@[reassoc]
theorem nativeUnitInput_comparison :
    nativeUnitInput Q ≫ (Q.secondFamilyPageTwoDerivedIso F 0 0).hom =
      F.toRightDerivedZero.app (complex.homology 0) := by
  simpa only [nativeUnitInput, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using
    ((injectiveResolution (complex.homology 0)).toRightDerivedZero_eq F).symm

/-- The ordinary zero-degree reader followed by the native single-homology coordinate. -/
def reader : (S.page 2).X (0, 0) ⟶ coefficient :=
  (Q.secondFamilyPageTwoZeroCoefficientIso F 0).hom ≫
    (singleObjHomologySelfIso (.up ℤ) 0 coefficient).hom

/-- The raw single-cycle and native injective unit read as the original input. -/
theorem input_unit_reader : inputClass ≫ nativeUnitInput Q ≫ reader Q = 𝟙 coefficient := by
  simp only [reader,
    CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoZeroCoefficientIso,
    Iso.trans_hom, Category.assoc,
    nativeUnitInput_comparison_assoc, Functor.rightDerivedZeroIsoSelf_inv_hom_id_app_assoc,
    Category.id_comp, inputClass, homologyπ_singleObjHomologySelfIso_hom,
    Iso.inv_hom_id]

/-- The literal class one is introduced before applying the readout. -/
def earlyClass : (S.page 2).X (0, 0) := (inputClass ≫ nativeUnitInput Q) (1 : ZMod 4)

/-- The early-page class has nonzero integer residue readout one. -/
theorem earlyClass_read : reader Q (earlyClass Q) = (1 : ZMod 4) := by
  simpa only [earlyClass, ModuleCat.comp_apply, ModuleCat.id_apply] using
    congrArg (fun f => f (1 : ZMod 4)) (input_unit_reader Q)

/-- The map is the actual coefficient spectral-sequence map, independent of the reader. -/
def coefficientMap (z : ℤ) : (S.page 2).X (0, 0) ⟶ (S.page 2).X (0, 0) :=
  ((spectralSequenceMap Q.bicomplex (z • 𝟙 F)).hom 2 (by omega)).f (0, 0)

/-- The native coefficient map has scalar readout through the ordinary CE chart. -/
theorem coefficientMap_reader (z : ℤ) :
    coefficientMap Q z ≫ reader Q = reader Q ≫ z • 𝟙 coefficient := by
  dsimp only [coefficientMap, reader,
    CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoZeroCoefficientIso,
    Iso.trans_hom]
  rw [Category.assoc, Q.secondFamilyPageTwoDerivedIso_naturality_assoc (z • 𝟙 F) 0 0,
    rightDerived_scalar_id_app F z 0 (complex.homology 0)]
  simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- Scalar two sends the literal early-page unit to a nonzero residue. -/
theorem coefficientTwo_read : reader Q (coefficientMap Q 2 (earlyClass Q)) = (2 : ZMod 4) := by
  have h := congrArg (fun f => f (earlyClass Q)) (coefficientMap_reader Q 2)
  have htwo : (2 : ℤ) • (1 : ZMod 4) = 2 := by decide
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, earlyClass_read, htwo] using h

/-- The scalar-two native page map does not kill the early-page class. -/
theorem coefficientTwo_nonzero : coefficientMap Q 2 (earlyClass Q) ≠ 0 := by
  intro h
  have hread := coefficientTwo_read Q
  rw [h] at hread
  change (reader Q).hom 0 = (2 : ZMod 4) at hread
  rw [map_zero] at hread
  exact (by decide : (0 : ZMod 4) ≠ 2) hread

/-- Two successive scalar-two coefficient maps have zero original residue readout. -/
theorem coefficientTwo_twice_read :
    reader Q (coefficientMap Q 2 (coefficientMap Q 2 (earlyClass Q))) = (0 : ZMod 4) := by
  have h := congrArg (fun f => f (coefficientMap Q 2 (earlyClass Q)))
    (coefficientMap_reader Q 2)
  have hzero : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, coefficientTwo_read, hzero] using h

end MathlibExtTest.CartanEilenberg.IntegerZeroColumnUnit
