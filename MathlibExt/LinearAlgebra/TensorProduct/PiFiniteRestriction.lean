/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Topology.Constructions

/-!
# Finite-coordinate splittings of the tensor-to-product comparison

Restricting the target of `TensorProduct.piRightHom` to a finite set gives a split
surjection. The section inverts the finite comparison and tensors the zero extension
on the right. Under the original comparison it extends the prescribed coordinates by
zero. Consequently the original comparison has dense range for the product topology.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  (N : Type*) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Restriction of the comparison to the coordinates in a finite set. -/
def piRightHomRestrict (s : Finset ι) :
    N ⊗[R] (∀ i, M i) →ₗ[S] ∀ i : s, N ⊗[R] M i :=
  (LinearMap.pi fun i : s ↦ LinearMap.proj (R := S) (φ := fun i ↦ N ⊗[R] M i) i.val).comp
    (piRightHom R S N M)

/-- Extend a dependent family from a finite set by zero. -/
def finsetPiExtendZero (s : Finset ι) : (∀ i : s, M i) →ₗ[R] ∀ i, M i := by
  classical
  exact
    { toFun := fun f i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0
      map_add' := fun f g ↦ by ext i; by_cases hi : i ∈ s <;> simp [hi]
      map_smul' := fun c f ↦ by ext i; by_cases hi : i ∈ s <;> simp [hi] }

@[simp] theorem finsetPiExtendZero_apply_mem (s : Finset ι) (f : ∀ i : s, M i)
    {i : ι} (hi : i ∈ s) : finsetPiExtendZero R M s f i = f ⟨i, hi⟩ := by
  classical
  simp [finsetPiExtendZero, hi]

@[simp] theorem finsetPiExtendZero_apply_notMem (s : Finset ι) (f : ∀ i : s, M i)
    {i : ι} (hi : i ∉ s) : finsetPiExtendZero R M s f i = 0 := by
  classical
  simp [finsetPiExtendZero, hi]

/-- Invert the native finite comparison and apply the tensor of zero extension. -/
def piRightHomFiniteSection (s : Finset ι) :
    (∀ i : s, N ⊗[R] M i) →ₗ[S] N ⊗[R] (∀ i, M i) := by
  classical
  exact (AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) (finsetPiExtendZero R M s)).comp
    (piRight R S N (fun i : s ↦ M i)).symm.toLinearMap

/-- The unrestricted comparison on a finite section is literal extension by zero on the output. -/
theorem piRightHom_comp_finiteSection (s : Finset ι) :
    (piRightHom R S N M).comp (piRightHomFiniteSection R S N M s) =
      finsetPiExtendZero S (fun i ↦ N ⊗[R] M i) s := by
  classical
  apply LinearMap.ext
  intro f
  let e := piRight R S N (fun i : s ↦ M i)
  have h : ∀ z : N ⊗[R] (∀ i : s, M i),
      piRightHom R S N M
        (AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) (finsetPiExtendZero R M s) z) =
      finsetPiExtendZero S (fun i ↦ N ⊗[R] M i) s (e z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul n a =>
      funext i
      by_cases hi : i ∈ s
      · simp [e, hi]
      · simp [e, hi]
    | add x y hx hy => simp only [map_add, hx, hy]
  change piRightHom R S N M
      (AlgebraTensorModule.map (LinearMap.id : N →ₗ[S] N) (finsetPiExtendZero R M s) (e.symm f)) = _
  rw [h, e.apply_symm_apply]

/-- The chosen linear map is a section of the finite restricted comparison. -/
theorem piRightHomRestrict_comp_finiteSection (s : Finset ι) :
    (piRightHomRestrict R S N M s).comp (piRightHomFiniteSection R S N M s) = LinearMap.id := by
  ext f i
  change piRightHom R S N M (piRightHomFiniteSection R S N M s f) i.val = f i
  exact (congrFun (DFunLike.congr_fun (piRightHom_comp_finiteSection R S N M s) f) i.val).trans
    (finsetPiExtendZero_apply_mem S (fun i ↦ N ⊗[R] M i) s f i.property)

/-- The tensor comparison has dense range in the product of any topologies on the output
factors. No topology on the source tensor product is involved. -/
theorem denseRange_piRightHom [∀ i, TopologicalSpace (N ⊗[R] M i)] :
    DenseRange (piRightHom R S N M) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨f, hf⟩ := hne
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp hU f hf
  let g : ∀ i : s, N ⊗[R] M i := fun i ↦ f i.val
  let z := piRightHomFiniteSection R S N M s g
  have hz : piRightHom R S N M z = finsetPiExtendZero S (fun i ↦ N ⊗[R] M i) s g :=
    DFunLike.congr_fun (piRightHom_comp_finiteSection R S N M s) g
  refine ⟨piRightHom R S N M z, hsub ?_, ⟨z, rfl⟩⟩
  intro i hi
  rw [hz, finsetPiExtendZero_apply_mem S (fun i ↦ N ⊗[R] M i) s g hi]
  exact (hu i hi).2

end TensorProduct
