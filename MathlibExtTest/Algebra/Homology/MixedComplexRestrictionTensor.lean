/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.StrongMonoidalTransport
public import MathlibExt.Algebra.Category.ModuleCat.AdditiveChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A nonzero kernel for the mixed restriction-of-scalars tensor comparison

For A=(ZMod2)[X] over the integers, the native lax tensor map takes
X⊗1−1⊗X to zero. An independent balanced coefficient decoder reads one
on this actual source class. Restriction is lax monoidal; this comparison
is not asserted to be strong or invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open Functor.LaxMonoidal
open scoped TensorProduct

namespace MixedComplexRestrictionTensorTests

abbrev A := Polynomial (ZMod 2)
def scalarMap : ℤ →+* A := Int.castRingHom A
abbrev restrict := ModuleCat.restrictScalars scalarMap
abbrev V := ModuleCat.of A A
abbrev RV := restrict.obj V

/-- The original constant native chain complex has zero differential. -/
def chain : ChainComplex (ModuleCat A) ℕ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- A nonzero mixed operator over A, alternating identity and zero. -/
def M : MixedComplex (ModuleCat A) where
  underlying := chain
  B n := if n % 2 = 0 then 𝟙 V else 0
  B_sq n := by
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']
  B_b_zero := by simp
  anticomm n := by simp

abbrev RM := restrict.mapMixedComplexObj M
abbrev RTensor := MixedComplex.tensorObj RM RM
abbrev ImageTensor := restrict.mapMixedComplexObj (MixedComplex.tensorObj M M)
abbrev comparison := MixedComplex.tensorMap restrict M M

/-- An integer-linear coefficient functional on the actual restricted module. -/
def coefficient (k : ℕ) : RV →ₗ[ℤ] ZMod 2 :=
  AddMonoidHom.toIntLinearMap
    { toFun p := p.coeff k
      map_zero' := by simp
      map_add' p q := by simp }

/-- Independently balanced multiplication of the two coefficient functionals. -/
def balancedCoefficient : RV →ₗ[ℤ] RV →ₗ[ℤ] ZMod 2 where
  toFun p :=
    { toFun q := coefficient 1 p * coefficient 0 q
      map_add' q r := by simp [coefficient, mul_add]
      map_smul' z q := by
        simp only [map_smul, mul_smul_comm] }
  map_add' p q := by ext r; simp [coefficient, add_mul]
  map_smul' z p := by ext q; simp only [map_smul, smul_mul_assoc]

def tensorCoefficient : RV ⊗[ℤ] RV →ₗ[ℤ] ZMod 2 := TensorProduct.lift balancedCoefficient

@[simp] theorem tensorCoefficient_tmul (p q : RV) :
    tensorCoefficient (p ⊗ₜ[ℤ] q) = p.coeff 1 * q.coeff 0 := by
  simp [tensorCoefficient, balancedCoefficient, coefficient]

/-- The coefficient reader is descended through the original native tensor
summands; its values were not defined using the tensor comparison. -/
def reader (n : ℕ) : RTensor.underlying.X n ⟶ ModuleCat.of ℤ (ZMod 2) :=
  HomologicalComplex.mapBifunctorDesc (fun _ _ _ => ModuleCat.ofHom tensorCoefficient)

/-- The standard nonzero class killed by balancing over A. -/
def kernelClass : RTensor.underlying.X 0 :=
  (HomologicalComplex.ιTensorObj RM.underlying RM.underlying 0 0 0 rfl)
    ((Polynomial.X : RV) ⊗ₜ[ℤ] (1 : RV) - (1 : RV) ⊗ₜ[ℤ] (Polynomial.X : RV))

theorem reader_kernelClass : reader 0 kernelClass = 1 := by
  have h := HomologicalComplex.ι_mapBifunctorDesc
    (fun _ _ _ => ModuleCat.ofHom tensorCoefficient) 0 0 rfl
  have hx := congrArg (fun f => f
    ((Polynomial.X : RV) ⊗ₜ[ℤ] (1 : RV) - (1 : RV) ⊗ₜ[ℤ] (Polynomial.X : RV))) h
  simpa [reader, kernelClass, ModuleCat.comp_apply] using hx

theorem kernelClass_nonzero : kernelClass ≠ 0 := by
  intro h
  have hx := reader_kernelClass
  rw [h] at hx
  norm_num at hx

/-- The actual native coefficient tensor map balances over A. -/
theorem native_lax_mu_kills :
    μ restrict V V
      ((Polynomial.X : RV) ⊗ₜ[ℤ] (1 : RV) - (1 : RV) ⊗ₜ[ℤ] (Polynomial.X : RV)) = 0 := by
  rw [map_sub, ModuleCat.restrictScalars_μ_tmul, ModuleCat.restrictScalars_μ_tmul]
  have h : (Polynomial.X : A) ⊗ₜ[A] (1 : A) = (1 : A) ⊗ₜ[A] (Polynomial.X : A) := by
    simpa only [smul_eq_mul, mul_one] using
      TensorProduct.smul_tmul (Polynomial.X : A) (1 : A) (1 : A)
  rw [h, sub_self]

/-- The general mixed tensor comparison kills this actual source class. -/
theorem comparison_kills_kernelClass : comparison.underlying.f 0 kernelClass = 0 := by
  have h := MixedComplex.ι_tensorMap restrict M M 0 0 0 rfl
  have hx := congrArg (fun f => f
    ((Polynomial.X : RV) ⊗ₜ[ℤ] (1 : RV) - (1 : RV) ⊗ₜ[ℤ] (Polynomial.X : RV))) h
  simpa [kernelClass, ModuleCat.comp_apply, native_lax_mu_kills] using hx

theorem comparison_not_injective : ¬ Function.Injective (comparison.underlying.f 0) := by
  intro h
  apply kernelClass_nonzero
  exact h (by simpa using comparison_kills_kernelClass)

/-- A nonzero tensorator input remains nonzero: the native unit identifies
the target class 1⊗A1 with the original coefficient one. -/
theorem comparison_one_nonzero :
    comparison.underlying.f 0
      ((HomologicalComplex.ιTensorObj RM.underlying RM.underlying 0 0 0 rfl)
        ((1 : RV) ⊗ₜ[ℤ] (1 : RV))) ≠ 0 := by
  have h := MixedComplex.ι_tensorMap restrict M M 0 0 0 rfl
  have hx := congrArg (fun f => f ((1 : RV) ⊗ₜ[ℤ] (1 : RV))) h
  intro hz
  rw [hz] at hx
  have targetReader : ImageTensor.underlying.X 0 ⟶ restrict.obj V :=
    restrict.map (HomologicalComplex.mapBifunctorDesc
      (fun _ _ _ => (λ_ V).hom))
  have hr := congrArg (fun x => targetReader x) hx
  simp [ModuleCat.comp_apply, ModuleCat.restrictScalars_μ_tmul,
    ModuleCat.restrictScalars.map_apply, HomologicalComplex.ι_mapBifunctorDesc,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at hr

/-- B compatibility is the actual general mapped-operator theorem, with
the same original positive-degree sign and no strongness premise. -/
theorem comparison_B_square :
    comparison.underlying.f 1 ≫ ImageTensor.B 1 =
      RTensor.B 1 ≫ comparison.underlying.f 2 := comparison.comm_B 1

theorem comparison_unit_scalar (z : ℤ) : ε restrict z = scalarMap z :=
  ModuleCat.restrictScalars_η scalarMap z

/-- The original tensor map also respects the nonzero native B0 image;
the comparison is useful even though its degree-zero kernel is nonzero. -/
theorem comparison_B_zero_square :
    comparison.underlying.f 0 ≫ ImageTensor.B 0 =
      RTensor.B 0 ≫ comparison.underlying.f 1 := comparison.comm_B 0

/-- Select the first positive target summand independently of the comparison. -/
def firstTargetCoordinate : (MixedComplex.tensorObj M M).underlying.X 1 ⟶ V :=
  HomologicalComplex.mapBifunctorDesc (fun p _ _ => if p = 1 then (λ_ V).hom else 0)

/-- The original B sends 1⊗1 into two distinct positive summands; the
first coordinate sees the original unit, even in characteristic two. -/
theorem firstTargetCoordinate_B :
    HomologicalComplex.ιTensorObj M.underlying M.underlying 0 0 0 rfl ≫
        (MixedComplex.tensorObj M M).B 0 ≫ firstTargetCoordinate = (λ_ V).hom := by
  rw [MixedComplex.tensorObj_B_ι_assoc, add_comp]
  simp [firstTargetCoordinate, M, chain, MixedComplex.tensorSign, Category.assoc]

/-- The target B image of the actual compared unit tensor has a nonzero
positive-degree coordinate. This is a computation, not an outcome premise. -/
theorem comparison_B_one_coordinate :
    restrict.map firstTargetCoordinate
        (ImageTensor.B 0 (comparison.underlying.f 0
          ((HomologicalComplex.ιTensorObj RM.underlying RM.underlying 0 0 0 rfl)
            ((1 : RV) ⊗ₜ[ℤ] (1 : RV))))) = 1 := by
  have h : HomologicalComplex.ιTensorObj RM.underlying RM.underlying 0 0 0 rfl ≫
      comparison.underlying.f 0 ≫ ImageTensor.B 0 ≫ restrict.map firstTargetCoordinate =
        μ restrict V V ≫ restrict.map (λ_ V).hom := by
    change HomologicalComplex.ιTensorObj RM.underlying RM.underlying 0 0 0 rfl ≫
      comparison.underlying.f 0 ≫ restrict.map ((MixedComplex.tensorObj M M).B 0) ≫
        restrict.map firstTargetCoordinate = _
    rw [MixedComplex.ι_tensorMap_assoc, ← restrict.map_comp, ← restrict.map_comp,
      firstTargetCoordinate_B]
  have hx := congrArg (fun f => f ((1 : RV) ⊗ₜ[ℤ] (1 : RV))) h
  simpa [ModuleCat.comp_apply, ModuleCat.restrictScalars_μ_tmul,
    ModuleCat.restrictScalars.map_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply] using hx

/-- The restriction comparison has a nonzero kernel, so it cannot be a
strong tensor isomorphism on this actual input. -/
theorem comparison_not_isIso : ¬ IsIso comparison := by
  intro h
  haveI := h
  haveI : IsIso comparison.underlying := inferInstance
  haveI : IsIso (comparison.underlying.f 0) := inferInstance
  have hm : Mono (comparison.underlying.f 0) := inferInstance
  exact comparison_not_injective ((ModuleCat.mono_iff_injective _).1 hm)

section ExtensionOfScalars

abbrev extend := ModuleCat.extendScalars scalarMap
abbrev IntegerUnit := MixedComplex.tensorUnit (C := ModuleCat ℤ)

/-- Extension of scalars uses the already-native strong tensor structure
and its actual colimit preservation; it requires no flatness assumption. -/
def extensionTensorUnitIso :
    MixedComplex.tensorObj (extend.mapMixedComplexObj IntegerUnit) (extend.mapMixedComplexObj IntegerUnit) ≅
      extend.mapMixedComplexObj (MixedComplex.tensorObj IntegerUnit IntegerUnit) :=
  MixedComplex.tensorMapIso extend IntegerUnit IntegerUnit

theorem extensionTensorUnitIso_hom : extensionTensorUnitIso.hom =
    MixedComplex.tensorMap extend IntegerUnit IntegerUnit :=
  MixedComplex.tensorMapIso_hom extend IntegerUnit IntegerUnit

/-- The original native extended unit tensor comparison is invertible,
whereas the restriction comparison above has its independently decoded kernel. -/
theorem extensionTensorUnit_isIso :
    IsIso (MixedComplex.tensorMap extend IntegerUnit IntegerUnit) := by
  rw [← extensionTensorUnitIso_hom]
  infer_instance

end ExtensionOfScalars

example : reader 0 kernelClass = 1 := reader_kernelClass
example : kernelClass ≠ 0 := kernelClass_nonzero
example : comparison.underlying.f 0 kernelClass = 0 := comparison_kills_kernelClass
example : ¬ Function.Injective (comparison.underlying.f 0) := comparison_not_injective
example : comparison.underlying.f 1 ≫ ImageTensor.B 1 =
    RTensor.B 1 ≫ comparison.underlying.f 2 := comparison_B_square
example : ε restrict (2 : ℤ) = 0 := by
  rw [ModuleCat.restrictScalars_η]
  norm_num [scalarMap]
example : ¬ IsIso comparison := comparison_not_isIso
example : IsIso (MixedComplex.tensorMap extend IntegerUnit IntegerUnit) := extensionTensorUnit_isIso
example : restrict.map firstTargetCoordinate
    (ImageTensor.B 0 (comparison.underlying.f 0
      ((HomologicalComplex.ιTensorObj RM.underlying RM.underlying 0 0 0 rfl)
        ((1 : RV) ⊗ₜ[ℤ] (1 : RV))))) = 1 := comparison_B_one_coordinate

end MixedComplexRestrictionTensorTests
