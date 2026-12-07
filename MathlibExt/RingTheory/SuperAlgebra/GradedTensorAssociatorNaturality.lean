/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator
public import MathlibExt.LinearAlgebra.TensorProduct.Graded.Map
import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator

/-! The native tensor map of parity-preserving algebra morphisms preserves the total grading.
These maps commute with the native associator without changing the order of the factors. -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R A A' B B' C C' : Type*} [CommRing R]
  [Ring A] [Ring A'] [Ring B] [Ring B'] [Ring C] [Ring C']
  [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B'] [Algebra R C] [Algebra R C']
  {𝒜 : ZMod 2 → Submodule R A} {𝒜' : ZMod 2 → Submodule R A'}
  {ℬ : ZMod 2 → Submodule R B} {ℬ' : ZMod 2 → Submodule R B'}
  {𝒞 : ZMod 2 → Submodule R C} {𝒞' : ZMod 2 → Submodule R C'}
  [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra ℬ] [GradedAlgebra ℬ']
  [GradedAlgebra 𝒞] [GradedAlgebra 𝒞']

private theorem factorProjection (f : 𝒜 →ₐᵍ[R] 𝒜') (i : ZMod 2) (a : A) :
    f (GradedAlgebra.proj 𝒜 i a) = GradedAlgebra.proj 𝒜' i (f a) :=
  map_directSumDecompose 𝒜 𝒜' f

private theorem map_component (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ')
    (i j : ZMod 2) (x : 𝒜 ᵍ⊗[R] ℬ) :
    map f g (parityComponent 𝒜 ℬ i j x) = parityComponent 𝒜' ℬ' i j (map f g x) := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  refine TensorProduct.inductionOn (motive := fun y ↦
    map f g (parityComponent 𝒜 ℬ i j (of R 𝒜 ℬ y)) =
      parityComponent 𝒜' ℬ' i j (map f g (of R 𝒜 ℬ y))) x ?_ ?_
  · intro a b
    change map f g (parityComponent 𝒜 ℬ i j (a ᵍ⊗ₜ[R] b)) =
      parityComponent 𝒜' ℬ' i j (map f g (a ᵍ⊗ₜ[R] b))
    simp only [parityComponent_tmul, map_tmul, factorProjection]
  · intro a b ha hb
    simp only [map_add, ha, hb]

private theorem map_projection (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ')
    (i : ZMod 2) (x : 𝒜 ᵍ⊗[R] ℬ) :
    map f g (parityProjection 𝒜 ℬ i x) = parityProjection 𝒜' ℬ' i (map f g x) := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    simp [parityProjection, map_component]

/-- The native tensor-product algebra map, regarded as a morphism of the total parity gradings. -/
def parityMap (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') :
    grading 𝒜 ℬ →ₐᵍ[R] grading 𝒜' ℬ' where
  toAlgHom := map f g
  map_mem := by
    rintro i _ ⟨x, rfl⟩
    exact ⟨map f g x, (map_projection f g i x).symm⟩

/-- The total-graded tensor morphism sends a pure tensor to the tensor of the two images. -/
@[simp] theorem parityMap_tmul (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') (a : A) (b : B) :
    parityMap f g (a ᵍ⊗ₜ[R] b) = f a ᵍ⊗ₜ[R] g b := map_tmul f g a b

/-- Reassociation commutes with the two nested native tensor-product maps of three graded
algebra morphisms. The grading and signed commutation assumptions are those of the associator. -/
theorem parityAssoc_naturality (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') (h : 𝒞 →ₐᵍ[R] 𝒞')
    (hA : GradedAlgebra.IsSupercommutative 𝒜) (hB : GradedAlgebra.IsSupercommutative ℬ)
    (hC : GradedAlgebra.IsSupercommutative 𝒞) (hA' : GradedAlgebra.IsSupercommutative 𝒜')
    (hB' : GradedAlgebra.IsSupercommutative ℬ') (hC' : GradedAlgebra.IsSupercommutative 𝒞') :
    (parityAssoc 𝒜' ℬ' 𝒞' hA' hB' hC').toAlgHom.comp (map (parityMap f g) h) =
      (map f (parityMap g h)).comp (parityAssoc 𝒜 ℬ 𝒞 hA hB hC).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro a b c
  change parityAssocHom 𝒜' ℬ' 𝒞' hA' hB' hC' (map (parityMap f g) h
    ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c)) =
      map f (parityMap g h) (parityAssocHom 𝒜 ℬ 𝒞 hA hB hC ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c))
  simp only [map_tmul, parityMap_tmul, parityAssocHom_tmul]

end GradedTensorProduct
