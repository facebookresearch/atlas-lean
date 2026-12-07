/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.TensorProductProductFiniteGeneration
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The range of the tensor-to-product map

A family of tensors comes from a single tensor with the product if and only if all its
components come from tensoring one finitely generated submodule of the left factor.
The criterion uses images, not injectivity of tensoring a submodule inclusion.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

universe uR uU uI uN

variable {R : Type uR} {U : Type uU} [CommSemiring R] [AddCommMonoid U] [Module R U]
  {I : Type uI} (N : I → Type uN) [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

private theorem piRightHom_rTensor_subtype (P : Submodule R U) (z : P ⊗[R] (∀ i, N i))
    (i : I) :
    piRightHom R R U N ((P.subtype.rTensor (∀ j, N j)) z) i =
      (P.subtype.rTensor (N i)) (piRightHom R R P N z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x f => simp only [LinearMap.rTensor_tmul, piRightHom_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- A family lies in the range of `piRightHom` exactly when its components each lift along
`P ⊗[R] N i → U ⊗[R] N i` for one finitely generated `R`-submodule `P` of `U`. -/
theorem mem_range_piRightHom_iff_exists_fg_submodule (y : ∀ i, U ⊗[R] N i) :
    y ∈ (piRightHom R R U N).range ↔
      ∃ P : Submodule R U, P.FG ∧ ∀ i, y i ∈ (P.subtype.rTensor (N i)).range := by
  classical
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := exists_finset z
    let P := Submodule.span R (↑(s.image Prod.fst) : Set U)
    let left (a : {a // a ∈ s}) : P :=
      ⟨a.val.1, Submodule.subset_span (Finset.mem_image_of_mem Prod.fst a.property)⟩
    refine ⟨P, ⟨s.image Prod.fst, rfl⟩, fun i ↦ ?_⟩
    refine ⟨∑ a ∈ s.attach, left a ⊗ₜ[R] a.val.2 i, ?_⟩
    simp only [map_sum, LinearMap.rTensor_tmul, left, Submodule.subtype_apply,
      Finset.sum_apply, piRightHom_tmul]
    exact Finset.sum_attach s (fun a : U × (∀ j, N j) ↦ a.1 ⊗ₜ[R] a.2 i)
  · rintro ⟨P, hP, hy⟩
    let : Module.Finite R P := Module.Finite.of_fg hP
    choose a ha using hy
    obtain ⟨z, hz⟩ := surjective_piRightHom_of_finite N a
    refine ⟨(P.subtype.rTensor (∀ j, N j)) z, funext fun i ↦ ?_⟩
    rw [piRightHom_rTensor_subtype, hz]
    exact ha i

end TensorProduct
