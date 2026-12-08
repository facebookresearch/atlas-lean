/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieBoundaryNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex

/-!
# Native homogeneous coefficient differential transport along Lie maps

The actual homogeneous inclusions are injective without coefficient
flatness. Transporting the ambient coefficient-boundary square through
these inclusions gives the differential square in every exterior
degree. The degree maps retain identities and composition of the
actual Lie and coefficient inputs, in independent carrier universes.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v v' v'' w w' w''

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {L' : Type v'} [LieRing L'] [LieAlgebra R L']
variable {M : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable {N : Type w'} [AddCommGroup N] [Module R N]
  [LieRingModule L' N] [LieModule R L' N]
variable (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
variable (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)

/-- Every actual homogeneous coefficient differential commutes with the equivariant Lie/coefficient input map. -/
theorem differential_naturality (n : ℕ) :
    (degreeMap R f g n).comp (coefficientDifferential R L M n) =
      (coefficientDifferential R L' N n).comp (degreeMap R f g (n + 1)) := by
  ext p
  apply DirectSum.subtype_rTensor_injective (fun k : ℕ => ⋀[R]^k L') N n
  change ((⋀[R]^n L').subtype.rTensor N)
    (degreeMap R f g n (coefficientDifferential R L M n p)) =
      ((⋀[R]^n L').subtype.rTensor N)
        (coefficientDifferential R L' N n (degreeMap R f g (n + 1) p))
  rw [degreeMap_inclusion, coefficientDifferential_inclusion_apply,
    coefficientDifferential_inclusion_apply, degreeMap_inclusion,
    boundary_naturality_apply R f g h]

/-- Identity Lie and coefficient inputs give the actual identity on each coefficient chain term. -/
theorem degreeMap_id (n : ℕ) :
    degreeMap R (LieHom.id : L →ₗ⁅R⁆ L) (LinearMap.id : M →ₗ[R] M) n = LinearMap.id := by
  apply TensorProduct.ext'
  intro a m
  rw [degreeMap_tmul, exteriorPower.map_id]
  rfl

section Composition

variable {L'' : Type v''} [LieRing L''] [LieAlgebra R L'']
variable {P : Type w''} [AddCommGroup P] [Module R P]
  [LieRingModule L'' P] [LieModule R L'' P]

/-- Composition of the actual degree maps agrees with composition of the native Lie and coefficient maps. -/
theorem degreeMap_comp (f' : L' →ₗ⁅R⁆ L'') (g' : N →ₗ[R] P) (n : ℕ) :
    (degreeMap R f' g' n).comp (degreeMap R f g n) =
      degreeMap R (f'.comp f) (g'.comp g) n := by
  apply TensorProduct.ext'
  intro a m
  change exteriorPower.map n f'.toLinearMap (exteriorPower.map n f.toLinearMap a)
    ⊗ₜ[R] g' (g m) = exteriorPower.map n (f'.comp f).toLinearMap a ⊗ₜ[R] g' (g m)
  congr 1
  exact (LinearMap.congr_fun
    (exteriorPower.map_comp (n := n) f.toLinearMap f'.toLinearMap) a).symm

end Composition

end ChevalleyEilenberg.CoefficientLieMap
