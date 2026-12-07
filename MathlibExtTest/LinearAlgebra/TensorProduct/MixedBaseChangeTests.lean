/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.MixedBaseChange
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero mixed residue base-change coordinates

The coefficient rings are ZMod 8 and a copy of ZMod 12 in universe four; their module
carriers live independently in universes two and three. The tensor ring acts through its
actual left and right algebra inclusions. A raw unit-coefficient mixed tensor is formed
before applying the mixed base-change equivalence. The independently formed integer tensor
class is detected as three in ZMod 4.

Multiplication by two and three in the two module factors extends through both coefficient
rings. Both routes through the mixed base-change square detect two, which differs from the
original three. The comparison input is never chosen through its inverse.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace MixedBaseChangeTests

private abbrev R := ZMod 8
private abbrev S := ULift.{4} (ZMod 12)
private abbrev M := ULift.{2} R
private abbrev N := ULift.{3} (ZMod 12)
private abbrev T := R ⊗[ℤ] S
private abbrev D := ZMod 4

private instance instMixedRightAlgebra : Algebra S T :=
  Algebra.TensorProduct.rightAlgebra

attribute [local instance] SMulCommClass.of_commMonoid

private abbrev P := (T ⊗[R] M) ⊗[T] (T ⊗[S] N)
private def m : M := ULift.up 1
private def n : N := ULift.up 3
private def rawIntegerClass : M ⊗[ℤ] N := m ⊗ₜ[ℤ] n
private def rawMixedClass : P :=
  (((1 : T) ⊗ₜ[R] m) ⊗ₜ[T] ((1 : T) ⊗ₜ[S] n))

private def comparison : P ≃ₗ[ℤ] M ⊗[ℤ] N :=
  TensorProduct.AlgebraTensorModule.mixedBaseChangeEquiv R S M N

private def residue8 : R →+* D := ZMod.castHom (by decide : 4 ∣ 8) D
private def residue12 : ZMod 12 →+* D := ZMod.castHom (by decide : 4 ∣ 12) D
private def residueM : M →ₗ[ℤ] D :=
  residue8.toAddMonoidHom.toIntLinearMap.comp
    ((ULift.moduleEquiv : M ≃ₗ[R] R).toLinearMap.restrictScalars ℤ)
private def residueN : N →ₗ[ℤ] D :=
  residue12.toAddMonoidHom.toIntLinearMap.comp
    ((ULift.moduleEquiv : N ≃ₗ[ZMod 12] ZMod 12).toLinearMap.restrictScalars ℤ)
private def detector : M ⊗[ℤ] N →ₗ[ℤ] D :=
  (LinearMap.mul' ℤ D).comp (TensorProduct.map residueM residueN)

private theorem rawIntegerClass_value : detector rawIntegerClass = 3 := by
  change residue8 (1 : R) * residue12 (3 : ZMod 12) = 3
  decide

private theorem rawIntegerClass_ne_zero : rawIntegerClass ≠ 0 := by
  intro h
  have hv := congrArg detector h
  rw [rawIntegerClass_value, map_zero] at hv
  exact (by decide : (3 : D) ≠ 0) hv

private theorem comparison_rawMixedClass : comparison rawMixedClass = rawIntegerClass :=
  TensorProduct.AlgebraTensorModule.mixedBaseChangeEquiv_unit_tmul R S M N m n

/-- The forward comparison is evaluated on the independently constructed unit input. -/
example : detector (comparison rawMixedClass) = (3 : D) := by
  rw [comparison_rawMixedClass]
  exact rawIntegerClass_value

/-- The inverse pure-tensor formula is usable with independent ring/carrier universes. -/
example : comparison.symm rawIntegerClass = rawMixedClass :=
  TensorProduct.AlgebraTensorModule.mixedBaseChangeEquiv_symm_tmul R S M N m n

/-- The detector proves the original integer tensor class is nonzero before the comparison. -/
example : rawIntegerClass ≠ 0 := rawIntegerClass_ne_zero

/-- The mixed source is nonzero because its actual comparison has a nonzero detector. -/
example : rawMixedClass ≠ 0 := by
  intro h
  have hv := congrArg comparison h
  rw [comparison_rawMixedClass, map_zero] at hv
  exact rawIntegerClass_ne_zero hv

private def f : M →ₗ[R] M := (2 : R) • LinearMap.id
private def g : N →ₗ[S] N := (ULift.up (3 : ZMod 12) : S) • LinearMap.id
private def mixedCoefficientMap : P →ₗ[T] P :=
  TensorProduct.map (f.baseChange T) (g.baseChange T)
private def integerCoefficientMap : M ⊗[ℤ] N →ₗ[ℤ] M ⊗[ℤ] N :=
  TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ)
private def mappedIntegerClass : M ⊗[ℤ] N := f m ⊗ₜ[ℤ] g n
private def top : P →ₗ[ℤ] M ⊗[ℤ] N :=
  comparison.toLinearMap.comp (mixedCoefficientMap.restrictScalars ℤ)
private def bottom : P →ₗ[ℤ] M ⊗[ℤ] N :=
  integerCoefficientMap.comp comparison.toLinearMap

private theorem mappedIntegerClass_value : detector mappedIntegerClass = 2 := by
  change residue8 ((2 : R) * 1) * residue12 ((3 : ZMod 12) * 3) = 2
  decide

private theorem top_rawMixedClass : top rawMixedClass = mappedIntegerClass := by
  change comparison (mixedCoefficientMap rawMixedClass) = mappedIntegerClass
  simp only [mixedCoefficientMap, rawMixedClass, TensorProduct.map_tmul,
    LinearMap.baseChange_tmul]
  exact TensorProduct.AlgebraTensorModule.mixedBaseChangeEquiv_unit_tmul R S M N (f m) (g n)

private theorem bottom_rawMixedClass : bottom rawMixedClass = mappedIntegerClass := by
  change integerCoefficientMap (comparison rawMixedClass) = mappedIntegerClass
  rw [comparison_rawMixedClass]
  change TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ)
    (m ⊗ₜ[ℤ] n) = f m ⊗ₜ[ℤ] g n
  exact TensorProduct.map_tmul (f.restrictScalars ℤ) (g.restrictScalars ℤ) m n

/-- Both concrete routes agree as actual tensor classes, before applying the detector. -/
example : top rawMixedClass = bottom rawMixedClass := by
  exact top_rawMixedClass.trans bottom_rawMixedClass.symm

/-- The scalar extensions through the two tensor-ring inclusions give the nonzero value two. -/
example : detector (top rawMixedClass) = (2 : D) := by
  rw [top_rawMixedClass]
  exact mappedIntegerClass_value

/-- The integer coefficient route is computed independently and gives the same value two. -/
example : detector (bottom rawMixedClass) = (2 : D) := by
  rw [bottom_rawMixedClass]
  exact mappedIntegerClass_value

/-- The actual coefficient map changes the observed class from three to two. -/
example : top rawMixedClass ≠ comparison rawMixedClass := by
  intro h
  have hv := congrArg detector h
  rw [top_rawMixedClass, mappedIntegerClass_value,
    comparison_rawMixedClass, rawIntegerClass_value] at hv
  exact (by decide : (2 : D) ≠ 3) hv

/-- The output of the square remains nonzero despite both rings having torsion. -/
example : bottom rawMixedClass ≠ 0 := by
  intro h
  have hv := congrArg detector h
  rw [bottom_rawMixedClass, mappedIntegerClass_value, map_zero] at hv
  exact (by decide : (2 : D) ≠ 0) hv

/-- Both input coefficient maps are nonidentity maps on their independently formed generators. -/
example : f ≠ LinearMap.id ∧ g ≠ LinearMap.id := by
  constructor
  · intro h
    have hv := congrArg (fun k : M →ₗ[R] M => (k (ULift.up 1)).down) h
    change (2 : R) = 1 at hv
    exact (by decide : (2 : R) ≠ 1) hv
  · intro h
    have hv := congrArg (fun k : N →ₗ[S] N => (k (ULift.up 1)).down) h
    change (3 : ZMod 12) = 1 at hv
    exact (by decide : (3 : ZMod 12) ≠ 1) hv

end MixedBaseChangeTests
