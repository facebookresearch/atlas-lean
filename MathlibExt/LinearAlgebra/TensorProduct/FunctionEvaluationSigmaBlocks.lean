/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor evaluation on a finite family of scalar function blocks

A scalar function on a dependent sum belongs to the block subalgebra when its
restriction to each fiber belongs to that fiber's prescribed scalar subalgebra.
For finitely many blocks, the native tensor–product comparison splits simultaneous
evaluation into the original evaluations on the fibers.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R ι : Type*} [CommSemiring R] {X : ι → Type*}
  (S : ∀ i, Subalgebra R (X i → R))

/-- View functions on a dependent sum as a family of functions on the fibers. -/
def sigmaBlockRestriction (B : Type*) [Semiring B] [Algebra R B] :
    ((Σ i, X i) → B) ≃ₐ[R] ∀ i, X i → B where
  toEquiv := Equiv.piCurry (fun (_ : ι) (_ : X _) ↦ B)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Scalar functions whose restriction to every block belongs to its given subalgebra. -/
def sigmaBlocks : Subalgebra R ((Σ i, X i) → R) :=
  (Subalgebra.pi Set.univ S).comap (sigmaBlockRestriction (R := R) (X := X) R).toAlgHom

/-- Restrict a scalar function on the dependent sum to the prescribed subalgebra on each block. -/
def sigmaBlocksEquiv : sigmaBlocks S ≃ₐ[R] ∀ i, S i where
  toFun s i := ⟨fun x ↦ s.val ⟨i, x⟩, s.property i trivial⟩
  invFun s := ⟨fun x ↦ (s x.1).val x.2, fun i _ ↦ (s i).property⟩
  left_inv s := Subtype.ext (funext fun x ↦ by cases x; rfl)
  right_inv s := funext fun i ↦ Subtype.ext rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Split a tensor over the dependent sum by the native comparison for finite products. -/
def sigmaBlocksTensorEquiv [Fintype ι] [DecidableEq ι]
    (B : Type*) [Semiring B] [Algebra R B] :
    sigmaBlocks S ⊗[R] B ≃ₗ[R] ∀ i, S i ⊗[R] B :=
  (sigmaBlocksEquiv S).toLinearEquiv.rTensor B ≪≫ₗ TensorProduct.piLeft R B (fun i ↦ S i)

variable {B : Type*} [Semiring B] [Algebra R B]

/-- At a point of block `i`, evaluating the original tensor equals evaluating its `i`th
component under the finite product comparison. -/
theorem tensorEvalPi_sigmaBlocks_apply [Fintype ι] [DecidableEq ι]
    (z : sigmaBlocks S ⊗[R] B) (i : ι) (x : X i) :
    (sigmaBlocks S).tensorEvalPi B z ⟨i, x⟩ =
      (S i).tensorEvalPi B (sigmaBlocksTensorEquiv S B z i) x := by
  induction z using TensorProduct.inductionOn with
  | tmul s b => rfl
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]

/-- The range on finitely many disjoint blocks is the product of the actual block ranges,
viewed as functions on the dependent sum by restriction. -/
theorem tensorEvalPi_sigmaBlocks_range [Finite ι] (B : Type*) [Semiring B] [Algebra R B] :
    ((sigmaBlocks S).tensorEvalPi B).range =
      (Subalgebra.pi Set.univ (fun i ↦ ((S i).tensorEvalPi B).range)).comap
        (sigmaBlockRestriction (R := R) (X := X) B).toAlgHom := by
  classical
  let _ := Fintype.ofFinite ι
  ext f
  rw [AlgHom.mem_range, Subalgebra.mem_comap, Subalgebra.mem_pi]
  constructor
  · rintro ⟨z, rfl⟩ i _
    apply (AlgHom.mem_range _).mpr
    exact ⟨sigmaBlocksTensorEquiv S B z i, funext fun x ↦
      (tensorEvalPi_sigmaBlocks_apply S z i x).symm⟩
  · intro hf
    have h (i : ι) := (AlgHom.mem_range _).mp (hf i trivial)
    choose z hz using h
    let e := sigmaBlocksTensorEquiv S B
    refine ⟨e.symm z, ?_⟩
    funext ix
    rcases ix with ⟨i, x⟩
    rw [tensorEvalPi_sigmaBlocks_apply]
    change (S i).tensorEvalPi B (e (e.symm z) i) x = f ⟨i, x⟩
    rw [e.apply_symm_apply]
    exact congrFun (hz i) x

end Subalgebra
