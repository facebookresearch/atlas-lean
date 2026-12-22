/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Uniform basis support in the tensor-to-product map

Under the native basis coordinate equivalences, the comparison sends a finitely
supported family of product vectors to its family of point coordinates. Its image
consists of the families supported on one common finite set of basis labels.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {R ι κ U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U] [DecidableEq κ]
  (b : Module.Basis κ R U) (N : ι → Type*) [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- The basis coordinate of a component of the native product comparison is the
corresponding component of the input tensor's basis coordinate. -/
theorem equivFinsuppOfBasisLeft_piRightHom_apply (z : U ⊗[R] (∀ i, N i)) (i : ι) (j : κ) :
    equivFinsuppOfBasisLeft b (piRightHom R R U N z i) j =
      equivFinsuppOfBasisLeft b z j i := by
  induction z using TensorProduct.inductionOn with
  | tmul u n =>
    rw [piRightHom_tmul, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]

/-- A tuple of tensors lies in the range of the native tensor-to-product map exactly
when the supports of its basis coordinates are all contained in a single finite set. -/
theorem mem_range_piRightHom_iff_uniformSupport (y : ∀ i, U ⊗[R] N i) :
    y ∈ (piRightHom R R U N).range ↔
      ∃ s : Finset κ, ∀ i, (equivFinsuppOfBasisLeft b (y i)).support ⊆ s := by
  classical
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(equivFinsuppOfBasisLeft b z).support, fun i j hj ↦ ?_⟩
    rw [Finsupp.mem_support_iff, equivFinsuppOfBasisLeft_piRightHom_apply b N] at hj
    exact Finsupp.mem_support_iff.mpr fun h ↦ hj (congrFun h i)
  · rintro ⟨s, hs⟩
    let coordinates : κ →₀ (∀ i, N i) := Finsupp.onFinset s
      (fun j i ↦ equivFinsuppOfBasisLeft b (y i) j) (by
        intro j hj
        by_contra hjs
        apply hj
        funext i
        exact Finsupp.notMem_support_iff.mp (fun hi ↦ hjs (hs i hi)))
    let z : U ⊗[R] (∀ i, N i) := (equivFinsuppOfBasisLeft b).symm coordinates
    refine ⟨z, ?_⟩
    funext i
    apply (equivFinsuppOfBasisLeft b).injective
    apply Finsupp.ext
    intro j
    rw [equivFinsuppOfBasisLeft_piRightHom_apply b N]
    change equivFinsuppOfBasisLeft b ((equivFinsuppOfBasisLeft b).symm coordinates) j i = _
    rw [LinearEquiv.apply_symm_apply]
    rfl

end TensorProduct
