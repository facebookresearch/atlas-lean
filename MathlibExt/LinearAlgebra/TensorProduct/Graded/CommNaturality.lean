/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.Graded.Map

/-! # Naturality of the Koszul swap -/

@[expose] public section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R ι : Type*} [CommSemiring ι] [DecidableEq ι] [Module ι (Additive ℤˣ)] [CommRing R]
variable {A A' B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
variable [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B']
variable {𝒜 : ι → Submodule R A} {𝒜' : ι → Submodule R A'}
variable {ℬ : ι → Submodule R B} {ℬ' : ι → Submodule R B'}
variable [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra ℬ] [GradedAlgebra ℬ']

private theorem comm_map_homogeneous (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ')
    {i j : ι} (a : 𝒜 i) (b : ℬ j) :
    comm 𝒜' ℬ' (map f g (a ᵍ⊗ₜ[R] b)) = map g f (comm 𝒜 ℬ (a ᵍ⊗ₜ[R] b)) := by
  let a' : 𝒜' i := ⟨f a, f.map_mem a.property⟩
  let b' : ℬ' j := ⟨g b, g.map_mem b.property⟩
  rw [map_tmul]
  change comm 𝒜' ℬ' (a' ᵍ⊗ₜ[R] b') = map g f (comm 𝒜 ℬ (a ᵍ⊗ₜ[R] b))
  rw [comm_coe_tmul_coe, comm_coe_tmul_coe, AlgHom.map_smul_of_tower, map_tmul]

/-- The Koszul swap is natural for graded algebra maps: swapping after mapping the factors
agrees with mapping the swapped factors after swapping. Both maps use the same sign on a
homogeneous tensor because the two factor maps preserve its degrees. -/
theorem comm_comp_map (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') :
    (comm 𝒜' ℬ').toAlgHom.comp (map f g) = (map g f).comp (comm 𝒜 ℬ).toAlgHom := by
  apply algHom_ext
  · apply AlgHom.toLinearMap_injective
    refine DirectSum.decompose_lhom_ext 𝒜 fun i ↦ LinearMap.ext fun a ↦ ?_
    exact comm_map_homogeneous f g a (1 : ℬ 0)
  · apply AlgHom.toLinearMap_injective
    refine DirectSum.decompose_lhom_ext ℬ fun j ↦ LinearMap.ext fun b ↦ ?_
    exact comm_map_homogeneous f g (1 : 𝒜 0) b

end GradedTensorProduct
