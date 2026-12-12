/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.BifunctorPartialExactness
public import MathlibExt.Algebra.Category.ModuleCat.ProjectiveBifunctorBalanceExactness
public import MathlibExt.CategoryTheory.Abelian.RightDerived.BalanceDegreeZeroUnits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# A transported tensor balance client over the ring of order four

The original tensor bifunctor over `ℤ/4` supplies the finite-exactness
constructor at projective inputs. Tensoring an input with the free rank-one
module is exact and preserves projectives, so the source-precomposition
instance applies. Exact restriction from `ℤ/4` to the integers then supplies
the target-postcomposition instance. Restriction is used on the target only;
no injective-source precomposition is asserted for it.

The original `(0,0)` total coprojection and native homology projection define
the common class before either derived reader. The two balance readers give
the same value `1`, and the doubled original class gives `2 ≠ 0` in `ℤ/4`.
This retains the zero-divisor control `2 * 2 = 0` and distinguishes doubling
from the identity. No balance identity or computing isomorphism is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.BifunctorPartialExactnessZModFour

abbrev R := ZMod 4
abbrev C := ModuleCat.{0} R
abbrev A := ModuleCat.{0} ℤ
abbrev unitModule : C := ModuleCat.of R R
abbrev tensor : C ⥤ C ⥤ C := ModuleCat.tensorBifunctorAt R

/-- Standard finite exactness at projective inputs supplies the new constructor. -/
instance tensor_projectivePartialExact : Functor.ProjectivePartialExact tensor :=
  Functor.ProjectivePartialExact.of_preservesFiniteLimits_colimits tensor
    (fun P hP => by
      letI : Projective P := hP
      letI : Module.Flat R P := inferInstance
      letI : (tensor.obj P).PreservesHomology :=
        ModuleCat.tensorBifunctorAt_left_preservesHomology_of_flat R P
      exact (tensor.obj P).preservesFiniteLimits_of_preservesHomology)
    (fun P hP => by
      letI : Projective P := hP
      letI : Module.Flat R P := inferInstance
      letI : (tensor.obj P).PreservesHomology :=
        ModuleCat.tensorBifunctorAt_left_preservesHomology_of_flat R P
      exact (tensor.obj P).preservesFiniteColimits_of_preservesHomology)
    (fun Q hQ => by
      letI : Projective Q := hQ
      letI : Module.Flat R Q := inferInstance
      letI : (tensor.flip.obj Q).PreservesHomology :=
        ModuleCat.tensorBifunctorAt_right_preservesHomology_of_flat R Q
      exact (tensor.flip.obj Q).preservesFiniteLimits_of_preservesHomology)
    (fun Q hQ => by
      letI : Projective Q := hQ
      letI : Module.Flat R Q := inferInstance
      letI : (tensor.flip.obj Q).PreservesHomology :=
        ModuleCat.tensorBifunctorAt_right_preservesHomology_of_flat R Q
      exact (tensor.flip.obj Q).preservesFiniteColimits_of_preservesHomology)

/-- The native input functor tensors with the free rank-one module. -/
abbrev unitTensor : C ⥤ C := tensor.obj unitModule

instance unitTensor_preservesHomology : unitTensor.PreservesHomology :=
  ModuleCat.tensorBifunctorAt_left_preservesHomology_of_flat R unitModule

instance unitTensor_preservesFiniteLimits : PreservesFiniteLimits unitTensor :=
  unitTensor.preservesFiniteLimits_of_preservesHomology

instance unitTensor_preservesFiniteColimits : PreservesFiniteColimits unitTensor :=
  unitTensor.preservesFiniteColimits_of_preservesHomology

/-- Source projectivity is earned from the native tensor-product projective instance. -/
instance unitTensor_preservesProjectives : unitTensor.PreservesProjectiveObjects where
  projective_obj {P} hP := by
    letI : Projective P := hP
    letI : Module.Projective R P := inferInstance
    change Projective (ModuleCat.of R (R ⊗[R] P))
    infer_instance

/-- The exact input functor instantiates the source-precomposition constructor. -/
abbrev sourceTensor : C ⥤ C ⥤ C :=
  unitTensor ⋙ tensor ⋙ (whiskeringLeft C C C).obj (𝟭 C)

instance sourceTensor_additive : sourceTensor.Additive := by
  dsimp [sourceTensor]
  infer_instance

instance sourceTensor_obj_additive (X : C) : (sourceTensor.obj X).Additive := by
  dsimp [sourceTensor]
  infer_instance

instance sourceTensor_projectivePartialExact : Functor.ProjectivePartialExact sourceTensor :=
  Functor.projectivePartialExact_precomposition tensor unitTensor (𝟭 C)

/-- Exact scalar restriction is a target functor, with no structural input-preservation premise. -/
abbrev restriction : C ⥤ A := ModuleCat.restrictScalars (algebraMap ℤ R)

abbrev transported : C ⥤ C ⥤ A :=
  sourceTensor ⋙ (whiskeringRight C C A).obj restriction

instance transported_additive : transported.Additive := by
  dsimp [transported]
  infer_instance

instance transported_obj_additive (X : C) : (transported.obj X).Additive := by
  dsimp [transported]
  infer_instance

instance transported_projectivePartialExact : Functor.ProjectivePartialExact transported :=
  Functor.projectivePartialExact_postcomposition sourceTensor restriction

abbrev P : ProjectiveResolution unitModule := ProjectiveResolution.self unitModule

local notation "c" => ComplexShape.down ℕ

local instance (B : HomologicalComplex₂ A c c) : B.HasTotal c :=
  HomologicalComplex₂.hasTotalDownNat B

abbrev total := Functor.projectiveResolutionBifunctorTotal transported P P

/-- The original tensor exists before total homology and both derived readers. -/
def primitive : (transported.obj unitModule).obj unitModule :=
  ((1 : R) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (1 : R)

def cell : (transported.obj unitModule).obj unitModule ⟶ total.X 0 :=
  (Functor.projectiveResolutionBifunctorBicomplex transported P P).ιTotal c 0 0 0 rfl

def commonClassMap : (transported.obj unitModule).obj unitModule ⟶ total.homology 0 :=
  cell ≫ total.pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ total).inv

def commonClass : total.homology 0 := commonClassMap.hom primitive

def doubledCommonClass : total.homology 0 := commonClassMap.hom ((2 : ℤ) • primitive)

theorem doubledCommonClass_eq_two_smul : doubledCommonClass = (2 : ℤ) • commonClass :=
  commonClassMap.hom.map_smul (2 : ℤ) primitive

/-- Both native tensor unitors give the actual original coefficient reader. -/
def coefficientIso : ((R ⊗[R] R) ⊗[R] R) ≃ₗ[R] R :=
  (TensorProduct.rid R (R ⊗[R] R)).trans (TensorProduct.lid R R)

def coefficientReader : (transported.obj unitModule).obj unitModule ⟶
    restriction.obj unitModule :=
  restriction.map (ModuleCat.ofHom coefficientIso.toLinearMap)

theorem coefficientReader_primitive : coefficientReader.hom primitive = 1 := by
  change coefficientIso (((1 : R) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (1 : R)) = 1
  simp [coefficientIso, TensorProduct.rid_tmul, TensorProduct.lid_tmul]

theorem coefficientReader_doubled : coefficientReader.hom ((2 : ℤ) • primitive) = 2 := by
  rw [map_smul, coefficientReader_primitive]
  norm_num [zsmul_eq_mul]

abbrev firstReader := Functor.projectiveBifunctorFirstDerivedReader transported P P 0
abbrev secondReader := Functor.projectiveBifunctorSecondDerivedReader transported P P 0
abbrev balance := Functor.projectiveBifunctorLeftDerivedBalanceIso transported P P 0

def firstClass := firstReader.hom.hom commonClass
def secondClass := secondReader.hom.hom commonClass
def firstDoubledClass := firstReader.hom.hom doubledCommonClass
def secondDoubledClass := secondReader.hom.hom doubledCommonClass

def firstReadout : ((transported.flip.obj unitModule).leftDerived 0).obj unitModule ⟶
    restriction.obj unitModule :=
  (transported.flip.obj unitModule).fromLeftDerivedZero.app unitModule ≫ coefficientReader

def secondReadout : ((transported.obj unitModule).leftDerived 0).obj unitModule ⟶
    restriction.obj unitModule :=
  (transported.obj unitModule).fromLeftDerivedZero.app unitModule ≫ coefficientReader

private theorem first_reader_term :
    total.pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ total).inv ≫ firstReader.hom ≫
        (transported.flip.obj unitModule).fromLeftDerivedZero.app unitModule =
      (Functor.projectiveResolutionBifunctorRightTotalAugmentation transported P P).f 0 ≫
        (Functor.projectiveResolutionBifunctorRightSingleTotalIso transported P P).inv.f 0 ≫
          (transported.flip.obj unitModule).map (P.π.f 0) := by
  rw [P.fromLeftDerivedZero_eq]
  simp only [firstReader, Functor.projectiveBifunctorFirstDerivedReader, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, homologyMapIso, Category.assoc, Iso.inv_hom_id_assoc]
  rw [ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    Iso.inv_hom_id_assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']

/-- The original cell and actual augmentation compute the first derived reader. -/
theorem commonClassMap_first_unit :
    commonClassMap ≫ firstReader.hom ≫
        (transported.flip.obj unitModule).fromLeftDerivedZero.app unitModule = 𝟙 _ := by
  simp only [commonClassMap, Category.assoc]
  rw [first_reader_term]
  have h := ((HomologicalComplex.eval A c 0).mapIso
    (Functor.projectiveResolutionBifunctorRightSingleTotalIso transported P P)).hom_inv_id_assoc
      ((transported.flip.obj unitModule).map (P.π.f 0))
  simp only [cell, Category.assoc,
    Functor.projectiveResolutionBifunctorRightTotalAugmentation,
    HomologicalComplex₂.ιTotal_map_assoc,
    Functor.projectiveResolutionBifunctorRightAugmentation_f_f]
  rw [← Functor.projectiveResolutionBifunctorRightSingleTotalIso_hom_f, h]
  change (transported.obj unitModule).map (𝟙 unitModule) ≫
    (transported.flip.obj unitModule).map (𝟙 unitModule) = 𝟙 _
  simp only [Functor.map_id, Category.id_comp]

theorem firstClass_read : firstReadout.hom firstClass = 1 := by
  have h := ConcreteCategory.congr_hom commonClassMap_first_unit primitive
  calc
    firstReadout.hom firstClass = coefficientReader.hom primitive :=
      congrArg coefficientReader.hom h
    _ = 1 := coefficientReader_primitive

theorem firstDoubledClass_read : firstReadout.hom firstDoubledClass = 2 := by
  have h := ConcreteCategory.congr_hom commonClassMap_first_unit ((2 : ℤ) • primitive)
  calc
    firstReadout.hom firstDoubledClass = coefficientReader.hom ((2 : ℤ) • primitive) :=
      congrArg coefficientReader.hom h
    _ = 2 := coefficientReader_doubled

/-- The actual balance comparison preserves the two readers of the same original class. -/
theorem balanced_commonClass : balance.hom.hom firstClass = secondClass :=
  ConcreteCategory.congr_hom
    (Functor.projectiveBifunctorLeftDerivedBalanceIso_reader transported P P 0) commonClass

theorem balanced_doubledCommonClass : balance.hom.hom firstDoubledClass = secondDoubledClass :=
  ConcreteCategory.congr_hom
    (Functor.projectiveBifunctorLeftDerivedBalanceIso_reader transported P P 0) doubledCommonClass

theorem balance_readout : balance.hom ≫ secondReadout = firstReadout := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ coefficientReader)
      (Functor.projectiveBifunctorLeftDerivedBalanceIso_unit transported P P))

theorem secondClass_read : secondReadout.hom secondClass = 1 := by
  rw [← balanced_commonClass]
  exact (ConcreteCategory.congr_hom balance_readout firstClass).trans firstClass_read

theorem secondDoubledClass_read : secondReadout.hom secondDoubledClass = 2 := by
  rw [← balanced_doubledCommonClass]
  exact (ConcreteCategory.congr_hom balance_readout firstDoubledClass).trans firstDoubledClass_read

theorem doubledCommonClass_ne_zero : doubledCommonClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x => firstReadout.hom (firstReader.hom.hom x)) h
  change firstReadout.hom firstDoubledClass = firstReadout.hom (firstReader.hom.hom 0) at hv
  rw [firstDoubledClass_read, map_zero, map_zero] at hv
  exact (by decide : (2 : R) ≠ 0) hv

theorem commonClass_ne_zero : commonClass ≠ 0 := by
  intro h
  apply doubledCommonClass_ne_zero
  rw [doubledCommonClass_eq_two_smul, h, smul_zero]

theorem doubledCommonClass_ne_commonClass : doubledCommonClass ≠ commonClass := by
  intro h
  have hv := congrArg (fun x => firstReadout.hom (firstReader.hom.hom x)) h
  change firstReadout.hom firstDoubledClass = firstReadout.hom firstClass at hv
  rw [firstDoubledClass_read, firstClass_read] at hv
  exact (by decide : (2 : R) ≠ 1) hv

/-- The coefficient ring has a nonzero zero divisor while both transported readers remain faithful. -/
example : (2 : R) ≠ 0 ∧ (2 : R) * 2 = 0 ∧
    firstReadout.hom firstDoubledClass = 2 ∧ secondReadout.hom secondDoubledClass = 2 := by
  exact ⟨by decide, by decide, firstDoubledClass_read, secondDoubledClass_read⟩

end MathlibExtTest.BifunctorPartialExactnessZModFour
