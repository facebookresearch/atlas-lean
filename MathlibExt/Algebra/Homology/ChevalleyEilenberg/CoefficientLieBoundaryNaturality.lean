/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientBoundary

/-!
# Naturality of coefficient boundaries under Lie morphisms

A Lie morphism and an equivariant linear coefficient map induce a tensor map on the exterior
algebra with coefficients. This map commutes with exterior insertion, the diagonal Lie action
and the signed coefficient boundary. Compatibility with the boundary follows from adjoint-action
naturality and the coefficient-boundary recursion. The scalar, Lie and coefficient carriers may
occupy independent universes; no flatness assumption or chosen basis is required.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v v' w w'

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {L' : Type v'} [LieRing L'] [LieAlgebra R L']
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type w'} [AddCommGroup N] [Module R N]
variable (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)

/-- The exterior algebra map induced by the Lie morphism, tensored with the coefficient map. -/
def ambientMap : ExteriorAlgebra R L ⊗[R] M →ₗ[R] ExteriorAlgebra R L' ⊗[R] N :=
  TensorProduct.map (ExteriorAlgebra.map f.toLinearMap).toLinearMap g

/-- On pure tensors, apply the exterior algebra map and the coefficient map to their respective
factors.
-/
@[simp] theorem ambientMap_tmul (a : ExteriorAlgebra R L) (m : M) :
    ambientMap R f g (a ⊗ₜ[R] m) = ExteriorAlgebra.map f.toLinearMap a ⊗ₜ[R] g m := rfl

/-- The n-th exterior power of the Lie morphism, tensored with the coefficient map. -/
def degreeMap (n : ℕ) : (⋀[R]^n L) ⊗[R] M →ₗ[R] (⋀[R]^n L') ⊗[R] N :=
  TensorProduct.map (exteriorPower.map n f.toLinearMap) g

/-- On pure tensors in degree n, apply the exterior power map and the coefficient map. -/
@[simp] theorem degreeMap_tmul (n : ℕ) (a : ⋀[R]^n L) (m : M) :
    degreeMap R f g n (a ⊗ₜ[R] m) = exteriorPower.map n f.toLinearMap a ⊗ₜ[R] g m := rfl

/-- The inclusion of the degree-n coefficient term commutes with the tensor map. -/
theorem degreeMap_inclusion (n : ℕ) (p : (⋀[R]^n L) ⊗[R] M) :
    ((⋀[R]^n L').subtype.rTensor N) (degreeMap R f g n p) =
      ambientMap R f g (((⋀[R]^n L).subtype.rTensor M) p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
      simp only [degreeMap_tmul, ambientMap_tmul, LinearMap.rTensor_tmul,
        Submodule.subtype_apply, exteriorPower.coe_map]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- Exterior insertion by x commutes with transport, with insertion by f x on the target. -/
theorem insertion_naturality (x : L) (p : ExteriorAlgebra R L ⊗[R] M) :
    ambientMap R f g (coefficientInsertion R L M x p) =
      coefficientInsertion R L' N (f x) (ambientMap R f g p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
      simp only [coefficientInsertion_tmul, ambientMap_tmul, map_mul,
        ExteriorAlgebra.map_apply_ι, LieHom.coe_toLinearMap]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

variable [LieRingModule L M] [LieModule R L M]
  [LieRingModule L' N] [LieModule R L' N]
variable (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)

/-- The diagonal Lie action commutes with equivariant Lie and coefficient transport. -/
theorem diagonalAction_naturality (x : L) (p : ExteriorAlgebra R L ⊗[R] M) :
    ambientMap R f g (coefficientDiagonalAction R L M x p) =
      coefficientDiagonalAction R L' N (f x) (ambientMap R f g p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
      have ha := LinearMap.congr_fun (ChevalleyEilenberg.adjointAction_naturality R L f x) a
      change ExteriorAlgebra.map f.toLinearMap (adjointAction R L x a) =
        adjointAction R L' (f x) (ExteriorAlgebra.map f.toLinearMap a) at ha
      simp only [coefficientDiagonalAction_tmul, map_add, ambientMap_tmul, ha, h]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- The coefficient boundary commutes with the equivariant tensor map. -/
theorem boundary_naturality :
    (ambientMap R f g).comp (coefficientBoundary R L M) =
      (coefficientBoundary R L' N).comp (ambientMap R f g) := by
  apply TensorProduct.ext'
  intro a m
  change ambientMap R f g (coefficientBoundary R L M (a ⊗ₜ[R] m)) =
    coefficientBoundary R L' N (ambientMap R f g (a ⊗ₜ[R] m))
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
      rw [coefficientBoundary_algebraMap_tmul, map_zero, ambientMap_tmul,
        AlgHom.commutes, coefficientBoundary_algebraMap_tmul]
  | add a b ha hb =>
      simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) ha hb
  | ι_mul a x ha =>
      rw [coefficientBoundary_ι_mul_tmul, map_sub, map_neg,
        diagonalAction_naturality R f g h, insertion_naturality R f g, ha,
        ambientMap_tmul, map_mul, ExteriorAlgebra.map_apply_ι,
        coefficientBoundary_ι_mul_tmul]

/-- The coefficient-boundary naturality identity evaluated on an exterior-algebra coefficient
tensor.
-/
theorem boundary_naturality_apply (p : ExteriorAlgebra R L ⊗[R] M) :
    ambientMap R f g (coefficientBoundary R L M p) =
      coefficientBoundary R L' N (ambientMap R f g p) :=
  LinearMap.congr_fun (boundary_naturality R f g h) p

end ChevalleyEilenberg.CoefficientLieMap
