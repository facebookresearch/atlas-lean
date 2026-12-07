/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # The right tensor unit for lifted integral motivic coefficients

The motivic Thom action takes coefficients in a fixed universe. Lower the integer factor
through its linear equivalence with `ℤ`, then apply the ordinary tensor right unitor.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom

open MathlibExt.AlgebraicGeometry.MotivicTorusClassModels

section

-- Use the tensor-product module instance to form the unitor. The requested map uses
-- the additive group's integer action on the same tensor product.
attribute [-instance] AddCommGroup.toIntModule

private def lowerUnit (A : ModuleCat.{1} ℤ) : TensorProduct ℤ A integerCoefficients →+ A :=
  (((ULift.moduleEquiv : ULift.{1} ℤ ≃ₗ[ℤ] ℤ).lTensor A).trans
    (TensorProduct.rid ℤ A)).toAddEquiv.toAddMonoidHom

private theorem lowerUnit_tmul (A : ModuleCat.{1} ℤ) (a : A) (z : ℤ) :
    lowerUnit A (TensorProduct.tmul ℤ a (ULift.up z)) = z • a :=
  Int.cast_smul_eq_zsmul ℤ z a

end

/-- For each coefficient module `A : ModuleCat.{1} ℤ`, the integral right-unit map
`A ⊗[ℤ] ULift ℤ →ₗ[ℤ] A` sends `a ⊗ lift(z)` to `z • a` for every `a` and `z`. -/
def native_integer_coefficient_units : IntegerCoefficientUnits where
  map A := { lowerUnit A with
    map_smul' := fun z t ↦ ((lowerUnit A).map_zsmul z t).trans (Int.cast_smul_eq_zsmul ℤ z _).symm }
  normalization := lowerUnit_tmul

end MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom
