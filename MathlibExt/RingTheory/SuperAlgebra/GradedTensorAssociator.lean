/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.GradedTensor

/-! # Reassociation of native supercommutative graded tensor products -/

public section

noncomputable section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R A B C : Type*} [CommRing R] [Ring A] [Ring B] [Ring C]
variable [Algebra R A] [Algebra R B] [Algebra R C]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
  (𝒞 : ZMod 2 → Submodule R C)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

private theorem totalSupercomm (hA : GradedAlgebra.IsSupercommutative 𝒜)
    (hB : GradedAlgebra.IsSupercommutative ℬ) :
    GradedAlgebra.IsSupercommutative (grading 𝒜 ℬ) := by
  let S := superCommAlgebra 𝒜 ℬ hA hB
  have mem {i : ZMod 2} {x : 𝒜 ᵍ⊗[R] ℬ} (hx : x ∈ grading 𝒜 ℬ i) :
      x ∈ S.parity.parityPiece i := by
    change x ∈ (parity 𝒜 ℬ).parityPiece i
    rw [parity_eq_gradeInvolution]
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · simp only [AlgHom.mem_parityPiece_zero, GradedAlgebra.gradeInvolution_of_mem _ hx,
        uzpow_zero, one_smul]
    · simp only [AlgHom.mem_parityPiece_one, GradedAlgebra.gradeInvolution_of_mem _ hx,
        uzpow_one, Units.neg_smul, one_smul]
  intro i j x y hx hy
  exact S.mul_comm_of_mem (mem hx) (mem hy)

local notation "AB" => grading 𝒜 ℬ
local notation "BC" => grading ℬ 𝒞
local notation "L" => grading AB 𝒞
local notation "D" => grading 𝒜 BC

variable (hA : GradedAlgebra.IsSupercommutative 𝒜)
  (hB : GradedAlgebra.IsSupercommutative ℬ) (hC : GradedAlgebra.IsSupercommutative 𝒞)

/-- Reassociate the native left-iterated Koszul tensor to the right. The two graded lifts
use the original inclusions of the three factors. -/
def parityAssocHom : L →ₐᵍ[R] D :=
  let h := totalSupercomm 𝒜 BC hA (totalSupercomm ℬ 𝒞 hB hC)
  parityLift AB 𝒞 D h
    (parityLift 𝒜 ℬ D h (parityIncludeLeft 𝒜 BC)
      ((parityIncludeRight 𝒜 BC).comp (parityIncludeLeft ℬ 𝒞)))
    ((parityIncludeRight 𝒜 BC).comp (parityIncludeRight ℬ 𝒞))

/-- Reassociate the native right-iterated Koszul tensor to the left, using the three
original inclusions into the left-iterated tensor. -/
def parityAssocInvHom : D →ₐᵍ[R] L :=
  let h := totalSupercomm AB 𝒞 (totalSupercomm 𝒜 ℬ hA hB) hC
  parityLift 𝒜 BC L h
    ((parityIncludeLeft AB 𝒞).comp (parityIncludeLeft 𝒜 ℬ))
    (parityLift ℬ 𝒞 L h ((parityIncludeLeft AB 𝒞).comp (parityIncludeRight 𝒜 ℬ))
      (parityIncludeRight AB 𝒞))

/-- The forward graded associator preserves the order of all three factors on pure tensors. -/
@[simp]
theorem parityAssocHom_tmul (a : A) (b : B) (c : C) :
    parityAssocHom 𝒜 ℬ 𝒞 hA hB hC ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c) =
      a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c) := by
  unfold parityAssocHom
  rw [parityLift_tmul, parityLift_tmul]
  change (((a ᵍ⊗ₜ[R] (1 : ℬ ᵍ⊗[R] 𝒞)) : 𝒜 ᵍ⊗[R] BC) *
      includeRight 𝒜 BC (b ᵍ⊗ₜ[R] (1 : C))) *
      includeRight 𝒜 BC ((1 : B) ᵍ⊗ₜ[R] c) = _
  rw [mul_assoc, ← map_mul, tmul_one_mul_one_tmul]
  exact tmul_one_mul_one_tmul 𝒜 BC a (b ᵍ⊗ₜ[R] c)

/-- The inverse graded associator preserves the order of all three factors on pure tensors. -/
@[simp]
theorem parityAssocInvHom_tmul (a : A) (b : B) (c : C) :
    parityAssocInvHom 𝒜 ℬ 𝒞 hA hB hC (a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c)) =
      (a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c := by
  unfold parityAssocInvHom
  rw [parityLift_tmul, parityLift_tmul]
  change includeLeft AB 𝒞 (a ᵍ⊗ₜ[R] (1 : B)) *
    (includeLeft AB 𝒞 ((1 : A) ᵍ⊗ₜ[R] b) *
      (((1 : 𝒜 ᵍ⊗[R] ℬ) ᵍ⊗ₜ[R] c) : AB ᵍ⊗[R] 𝒞)) = _
  rw [← mul_assoc, ← map_mul, tmul_one_mul_one_tmul]
  exact tmul_one_mul_one_tmul AB 𝒞 (a ᵍ⊗ₜ[R] b) c

/-- The native algebra equivalence whose two directions are the graded associator maps.
No condition on the scalar characteristic is required. -/
def parityAssoc : ((AB ᵍ⊗[R] 𝒞)) ≃ₐ[R] (𝒜 ᵍ⊗[R] BC) := by
  let f := parityAssocHom 𝒜 ℬ 𝒞 hA hB hC
  let g := parityAssocInvHom 𝒜 ℬ 𝒞 hA hB hC
  refine AlgEquiv.ofAlgHom f.toAlgHom g.toAlgHom ?_ ?_
  · apply AlgHom.toLinearMap_injective
    apply hom_ext
    apply TensorProduct.ext_threefold'
    intro a b c
    change f (g (a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c))) = a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c)
    simp only [f, g, parityAssocInvHom_tmul, parityAssocHom_tmul]
  · apply AlgHom.toLinearMap_injective
    apply hom_ext
    apply TensorProduct.ext_threefold
    intro a b c
    change g (f ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c)) = (a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c
    simp only [f, g, parityAssocHom_tmul, parityAssocInvHom_tmul]

end GradedTensorProduct
