/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.GradedTensor

/-! # The Koszul swap preserves the native total grading -/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

private theorem comm_component_mem (i j : ZMod 2) (x : 𝒜 ᵍ⊗[R] ℬ) :
    comm 𝒜 ℬ (parityComponent 𝒜 ℬ i j x) ∈ grading ℬ 𝒜 (i + j) := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [parityComponent_tmul]
    let ai : 𝒜 i := DirectSum.decompose 𝒜 a i
    let bj : ℬ j := DirectSum.decompose ℬ b j
    change comm 𝒜 ℬ (ai ᵍ⊗ₜ[R] bj) ∈ grading ℬ 𝒜 (i + j)
    rw [comm_coe_tmul_coe, add_comm i j, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    exact (grading ℬ 𝒜 (j + i)).smul_mem _ (tmul_mem_grading ℬ 𝒜 bj.property ai.property)
  | add x y hx hy =>
    simp only [map_add]
    exact (grading ℬ 𝒜 (i + j)).add_mem hx hy

/-- The native signed swap preserves the total degree of the constructed graded tensor.
This uses the factorwise projection components, not parity eigenspace identification. -/
theorem comm_mem_grading {i : ZMod 2} {x : 𝒜 ᵍ⊗[R] ℬ} (hx : x ∈ grading 𝒜 ℬ i) :
    comm 𝒜 ℬ x ∈ grading ℬ 𝒜 i := by
  obtain ⟨y, rfl⟩ := hx
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · change comm 𝒜 ℬ (parityComponent 𝒜 ℬ 0 0 y + parityComponent 𝒜 ℬ 1 1 y) ∈ grading ℬ 𝒜 0
    rw [map_add]
    exact (grading ℬ 𝒜 0).add_mem (comm_component_mem 𝒜 ℬ 0 0 y) (comm_component_mem 𝒜 ℬ 1 1 y)
  · change comm 𝒜 ℬ (parityComponent 𝒜 ℬ 0 1 y + parityComponent 𝒜 ℬ 1 0 y) ∈ grading ℬ 𝒜 1
    rw [map_add]
    exact (grading ℬ 𝒜 1).add_mem (comm_component_mem 𝒜 ℬ 0 1 y) (comm_component_mem 𝒜 ℬ 1 0 y)

/-- The original Koszul swap, regarded as a graded algebra morphism between the two
native total gradings. Its underlying algebra map is `comm`. -/
def parityComm : grading 𝒜 ℬ →ₐᵍ[R] grading ℬ 𝒜 where
  toAlgHom := (comm 𝒜 ℬ).toAlgHom
  map_mem := comm_mem_grading 𝒜 ℬ

end GradedTensorProduct
