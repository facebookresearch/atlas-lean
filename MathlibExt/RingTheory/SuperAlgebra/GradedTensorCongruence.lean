/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociatorNaturality

/-! # Congruence for the native total-graded Koszul tensor -/

public section
noncomputable section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R A A' B B' : Type*} [CommRing R] [Ring A] [Ring A'] [Ring B] [Ring B']
variable [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B']
variable {𝒜 : ZMod 2 → Submodule R A} {𝒜' : ZMod 2 → Submodule R A'}
variable {ℬ : ZMod 2 → Submodule R B} {ℬ' : ZMod 2 → Submodule R B'}
variable [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra ℬ] [GradedAlgebra ℬ']

private def congrForward (e : A ≃ₐ[R] A')
    (he : ∀ ⦃i a⦄, a ∈ 𝒜 i → e a ∈ 𝒜' i) : 𝒜 →ₐᵍ[R] 𝒜' where
  toAlgHom := e.toAlgHom
  map_mem ha := he ha

private def congrBackward (e : A ≃ₐ[R] A')
    (he : ∀ ⦃i a⦄, a ∈ 𝒜 i → e a ∈ 𝒜' i) : 𝒜' →ₐᵍ[R] 𝒜 where
  toAlgHom := e.symm.toAlgHom
  map_mem {i a} ha := by
    change e.symm a ∈ 𝒜 i
    have h : (DirectSum.decompose 𝒜 (e.symm a) i : A) = e.symm a := by
      apply e.injective
      have hmap := (congrForward e he).toGradedRingHom.map_directSumDecompose
        (x := e.symm a) (i := i)
      change e (DirectSum.decompose 𝒜 (e.symm a) i) =
        (DirectSum.decompose 𝒜' (e (e.symm a)) i : A') at hmap
      rw [e.apply_symm_apply] at hmap ⊢
      exact hmap.trans (DirectSum.decompose_of_mem_same 𝒜' ha)
    rw [← h]
    exact (DirectSum.decompose 𝒜 (e.symm a) i).property

variable (e : A ≃ₐ[R] A') (f : B ≃ₐ[R] B')
variable (he : ∀ ⦃i a⦄, a ∈ 𝒜 i → e a ∈ 𝒜' i) (hf : ∀ ⦃i b⦄, b ∈ ℬ i → f b ∈ ℬ' i)

/-- Grade-preserving algebra equivalences on the factors give an equivalence of their native
Koszul tensors. Its two directions are the native tensor maps of the factor maps and of their
inverses, with the original total gradings. -/
def parityCongr : (𝒜 ᵍ⊗[R] ℬ) ≃ₐ[R] (𝒜' ᵍ⊗[R] ℬ') := by
  let forward := parityMap (congrForward e he) (congrForward f hf)
  let backward := parityMap (congrBackward e he) (congrBackward f hf)
  refine AlgEquiv.ofAlgHom forward.toAlgHom backward.toAlgHom ?_ ?_
  · apply AlgHom.toLinearMap_injective
    apply hom_ext
    apply TensorProduct.ext'
    intro a b
    change forward (backward (a ᵍ⊗ₜ[R] b)) = a ᵍ⊗ₜ[R] b
    rw [parityMap_tmul, parityMap_tmul]
    change (e (e.symm a) ᵍ⊗ₜ[R] f (f.symm b) : 𝒜' ᵍ⊗[R] ℬ') = _
    rw [e.apply_symm_apply, f.apply_symm_apply]
  · apply AlgHom.toLinearMap_injective
    apply hom_ext
    apply TensorProduct.ext'
    intro a b
    change backward (forward (a ᵍ⊗ₜ[R] b)) = a ᵍ⊗ₜ[R] b
    rw [parityMap_tmul, parityMap_tmul]
    change (e.symm (e a) ᵍ⊗ₜ[R] f.symm (f b) : 𝒜 ᵍ⊗[R] ℬ) = _
    rw [e.symm_apply_apply, f.symm_apply_apply]

/-- The tensor equivalence acts factorwise on pure tensors. -/
@[simp]
theorem parityCongr_tmul (a : A) (b : B) :
    parityCongr e f he hf (a ᵍ⊗ₜ[R] b) = e a ᵍ⊗ₜ[R] f b := by
  change parityMap (congrForward e he) (congrForward f hf) (a ᵍ⊗ₜ[R] b) = _
  exact parityMap_tmul _ _ a b

/-- The inverse tensor equivalence acts by the two actual factor inverses. -/
@[simp]
theorem parityCongr_symm_tmul (a : A') (b : B') :
    (parityCongr e f he hf).symm (a ᵍ⊗ₜ[R] b) = e.symm a ᵍ⊗ₜ[R] f.symm b := by
  change parityMap (congrBackward e he) (congrBackward f hf) (a ᵍ⊗ₜ[R] b) = _
  exact parityMap_tmul _ _ a b

/-- The tensor equivalence and its inverse preserve the native total grading. -/
theorem parityCongr_mem_iff {i : ZMod 2} {x : 𝒜 ᵍ⊗[R] ℬ} :
    parityCongr e f he hf x ∈ grading 𝒜' ℬ' i ↔ x ∈ grading 𝒜 ℬ i := by
  constructor
  · intro hx
    have h := (parityMap (congrBackward e he) (congrBackward f hf)).map_mem hx
    change (parityCongr e f he hf).symm ((parityCongr e f he hf) x) ∈ grading 𝒜 ℬ i at h
    simpa only [AlgEquiv.symm_apply_apply] using h
  · exact (parityMap (congrForward e he) (congrForward f hf)).map_mem

end GradedTensorProduct
