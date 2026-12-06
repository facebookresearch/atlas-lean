/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Naturality of tensor comparison for compatible scalar actions

For compatible ground and algebra actions, the native tensor comparison commutes with
linear maps in both factors. The comparison is the same pure tensor in the two balanced
tensor products; no residue-specific tensor construction is needed.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace TensorProduct

universe uR uA uM uN uP uQ

variable (R : Type uR) (A : Type uA) [CommSemiring R] [CommSemiring A] [Algebra R A]
  {M : Type uM} {N : Type uN} {P : Type uP} {Q : Type uQ}
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]
  [Module A M] [Module A N] [Module A P] [Module A Q]
  [IsScalarTower R A M] [IsScalarTower R A N]
  [IsScalarTower R A P] [IsScalarTower R A Q]
  [SMulCommClass R A M] [SMulCommClass R A P]
  [CompatibleSMul R A M N] [CompatibleSMul A R M N]
  [CompatibleSMul R A P Q] [CompatibleSMul A R P Q]

attribute [local instance] SMulCommClass.symm

/-- The native compatible-action equivalence is natural in both factor maps.
The algebra-linear maps are restricted to the given ground actions; the coefficient and
carrier universes are independent. -/
theorem equivOfCompatibleSMul_naturality (f : M →ₗ[A] P) (g : N →ₗ[A] Q) :
    (TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)).comp
        (equivOfCompatibleSMul R A R M N).toLinearMap =
      (equivOfCompatibleSMul R A R P Q).toLinearMap.comp
        ((TensorProduct.map f g).restrictScalars R) := by
  let lhsMap : M ⊗[A] N →ₗ[R] P ⊗[R] Q :=
    (TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)).comp
      (equivOfCompatibleSMul R A R M N).toLinearMap
  let rhsMap : M ⊗[A] N →ₗ[R] P ⊗[R] Q :=
    (equivOfCompatibleSMul R A R P Q).toLinearMap.comp
      ((TensorProduct.map f g).restrictScalars R)
  change lhsMap = rhsMap
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n => rfl
  | add x y hx hy =>
    exact (lhsMap.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (rhsMap.map_add x y).symm)

end TensorProduct
