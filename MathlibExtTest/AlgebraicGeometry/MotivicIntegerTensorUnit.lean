/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicIntegerTensorUnit

/-! Naturality and uniqueness of the coefficient reduction on arbitrary tensors. -/

open MathlibExt.AlgebraicGeometry.MotivicTorusClassModels
open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

private noncomputable abbrev unitMap := native_integer_coefficient_units.map

example (A B : ModuleCat.{1} ℤ) (f : A →ₗ[ℤ] B) (t : TensorProduct ℤ A integerCoefficients) :
    f (unitMap A t) = unitMap B (f.rTensor integerCoefficients t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a z =>
    obtain ⟨z⟩ := z
    rw [LinearMap.rTensor_tmul, native_integer_coefficient_units.normalization,
      native_integer_coefficient_units.normalization]
    exact f.toAddMonoidHom.map_zsmul z a
  | add x y hx hy => simp only [map_add, hx, hy]

example (A : ModuleCat.{1} ℤ) (g : TensorProduct ℤ A integerCoefficients →ₗ[ℤ] A)
    (hg : ∀ (a : A) (z : ℤ), g (TensorProduct.tmul ℤ a (ULift.up z)) = z • a) :
    g = unitMap A := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a z =>
    obtain ⟨z⟩ := z
    exact (hg a z).trans (native_integer_coefficient_units.normalization A a z).symm
  | add x y hx hy => simp only [map_add, hx, hy]
