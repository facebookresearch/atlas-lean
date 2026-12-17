/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.BimoduleTensor
public import MathlibExtTest.LinearAlgebra.TensorProduct.Balanced.MoritaFinite
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.NormNum

/-!
# Original integral matrix Morita classes in finite-module tensor transport

The published regular matrix-ring contractions supply the actual Morita
input. Its finite-module tensor functor retains the original quotient and
the constructed regular unitor. The off-diagonal matrix units give nonzero
classes, different forward and reverse coefficient images, and an actual
nilpotent coefficient map killing a proved nonzero class.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct.Balanced.Morita.PublicFiniteFrames

namespace MathlibExtTest.FGMatrixMorita

abbrev R := MatrixRing
abbrev regular : FGModuleCat.{0} R := FGModuleCat.of R R

local instance : Module ℤ R := AddCommGroup.toIntModule R

/-- The finite Morita tensor is built from the original published contractions. -/
def actualFunctor : FGModuleCat.{0} R ⥤ FGModuleCat.{0} R :=
  FGModuleCat.bimoduleTensorMoritaFunctor R R R R
    (selfContraction R) (selfContraction_left R)
    (selfContraction R) (selfContraction_left R)

/-- The original finite tensor functor is the canonical native Morita restriction. -/
theorem actualFunctor_nativeMorita : actualFunctor =
    (ModuleCat.bimoduleTensorMoritaEquivalence R R R R
      (selfContraction R) (selfContraction_left R)
      (selfContraction R) (selfContraction_left R)).fgModuleCatEquivalence.functor :=
  FGModuleCat.bimoduleTensorMoritaFunctor_eq R R R R _ _ _ _

/-- The original regular unitor is the coefficient reader of this actual finite tensor. -/
def readout : actualFunctor.obj regular ≅ regular := by
  change (FGModuleCat.bimoduleTensor (R := R) (S := R) R).obj regular ≅ regular
  exact FGModuleCat.bimoduleTensorUnitIso R regular

/-- A literal pure class in the actual finite Morita tensor object. -/
def pure (a x : R) : actualFunctor.obj regular := by
  letI : Module ℤ regular := Module.compHom regular (algebraMap ℤ R)
  exact TensorProduct.Balanced.mk ℤ R R regular a x

/-- The earned reader retains the original ordered matrix product. -/
theorem readout_pure (a x : R) : readout.hom.hom.hom (pure a x) = a * x := by
  simpa only [readout, pure, smul_eq_mul] using
    FGModuleCat.bimoduleTensorUnitIso_mk R regular a x

/-- Right multiplication is a genuine left-linear map of finite matrix modules. -/
def rightMap (a : R) : regular ⟶ regular :=
  FGModuleCat.ofHom (LinearMap.mulRight R a)

@[simp] theorem rightMap_apply (a x : R) : (rightMap a).hom.hom x = x * a := rfl

/-- The original finite-module map changes only the second factor of the pure class. -/
theorem map_pure (b a x : R) :
    (actualFunctor.map (rightMap b)).hom.hom (pure a x) = pure a (x * b) := by
  change ((FGModuleCat.bimoduleTensor (R := R) (S := R) R).map (rightMap b)).hom.hom
      (TensorProduct.Balanced.mk ℤ R R regular a x) =
    TensorProduct.Balanced.mk ℤ R R regular a (x * b)
  exact FGModuleCat.bimoduleTensor_map_mk R (rightMap b) a x

/-- The same original reader proves injectivity using its actual inverse. -/
private theorem readout_injective : Function.Injective readout.hom.hom.hom := by
  intro x y h
  have hx := congrArg (fun f : actualFunctor.obj regular ⟶ actualFunctor.obj regular =>
    f.hom.hom x) readout.hom_inv_id
  have hy := congrArg (fun f : actualFunctor.obj regular ⟶ actualFunctor.obj regular =>
    f.hom.hom y) readout.hom_inv_id
  change readout.inv.hom.hom.hom (readout.hom.hom.hom x) = x at hx
  change readout.inv.hom.hom.hom (readout.hom.hom.hom y) = y at hy
  have hh := congrArg (fun z : R => readout.inv.hom.hom.hom z) h
  rw [hx, hy] at hh
  exact hh

def e11 : R := Matrix.single 0 0 1
def e12 : R := Matrix.single 0 1 1
def e21 : R := Matrix.single 1 0 1
def e22 : R := Matrix.single 1 1 1

/-- The original off-diagonal coefficient class, before applying a map. -/
def class12 : actualFunctor.obj regular := pure e12 1

/-- The original opposite off-diagonal coefficient class. -/
def class21 : actualFunctor.obj regular := pure e21 1

theorem class12_readout : readout.hom.hom.hom class12 = e12 := by
  rw [class12, readout_pure, mul_one]

theorem class21_readout : readout.hom.hom.hom class21 = e21 := by
  rw [class21, readout_pure, mul_one]

/-- This is a nonzero class in the actual tensor quotient, not a supplied witness. -/
theorem class12_ne_zero : class12 ≠ 0 := by
  intro h
  have hx := congrArg (fun x : actualFunctor.obj regular => readout.hom.hom.hom x) h
  rw [class12_readout, map_zero] at hx
  have h01 := congrArg (fun a : R => a 0 1) hx
  norm_num [e12, Matrix.single_apply] at h01

/-- The opposite original class is also genuinely nonzero. -/
theorem class21_ne_zero : class21 ≠ 0 := by
  intro h
  have hx := congrArg (fun x : actualFunctor.obj regular => readout.hom.hom.hom x) h
  rw [class21_readout, map_zero] at hx
  have h10 := congrArg (fun a : R => a 1 0) hx
  norm_num [e21, Matrix.single_apply] at h10

/-- Forward coefficient transport reads the original first diagonal matrix unit. -/
theorem forward_readout :
    readout.hom.hom.hom ((actualFunctor.map (rightMap e21)).hom.hom class12) = e11 := by
  rw [class12, map_pure, readout_pure, one_mul]
  simp only [e12, e21, e11, Matrix.single_mul_single_same, one_mul]

/-- Reverse transport reads the second diagonal unit in the same original coordinate. -/
theorem reverse_readout :
    readout.hom.hom.hom ((actualFunctor.map (rightMap e12)).hom.hom class21) = e22 := by
  rw [class21, map_pure, readout_pure, one_mul]
  simp only [e21, e12, e22, Matrix.single_mul_single_same, one_mul]

/-- The differently ordered actual tensor images are unequal. -/
theorem actual_images_order_ne :
    (actualFunctor.map (rightMap e21)).hom.hom class12 ≠
      (actualFunctor.map (rightMap e12)).hom.hom class21 := by
  intro h
  have hx := congrArg (fun x : actualFunctor.obj regular => readout.hom.hom.hom x) h
  rw [forward_readout, reverse_readout] at hx
  have h00 := congrArg (fun a : R => a 0 0) hx
  norm_num [e11, e22, Matrix.single_apply] at h00

/-- The nilpotent coefficient map has zero coordinate on the original nonzero class. -/
theorem nilpotent_readout :
    readout.hom.hom.hom ((actualFunctor.map (rightMap e12)).hom.hom class12) = 0 := by
  rw [class12, map_pure, readout_pure, one_mul]
  simp [e12, Matrix.single_mul_single_of_ne]

/-- The actual coefficient image is zero because the constructed reader is injective. -/
theorem nilpotent_kills_class12 :
    (actualFunctor.map (rightMap e12)).hom.hom class12 = 0 := by
  apply readout_injective
  rw [nilpotent_readout, map_zero]

example : class12 ≠ 0 := class12_ne_zero
example : class21 ≠ 0 := class21_ne_zero
example :
    (actualFunctor.map (rightMap e21)).hom.hom class12 ≠
      (actualFunctor.map (rightMap e12)).hom.hom class21 := actual_images_order_ne
example : class12 ≠ 0 ∧ (actualFunctor.map (rightMap e12)).hom.hom class12 = 0 :=
  ⟨class12_ne_zero, nilpotent_kills_class12⟩

end MathlibExtTest.FGMatrixMorita
