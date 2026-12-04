/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.TensorFiltration
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Koszul tensor products of super-Weil algebras

For arbitrary native `ZMod 2` gradings, the tensor augmentation of two graded scalar maps is
invariant under tensor parity. Let `W` and `W'` be super-Weil algebras on `A` and `B` over a
field `k` whose parity eigenspaces carry supplied gradings. Their native Koszul tensor product
`W.super.parity.parityPiece ᵍ⊗[k] W'.super.parity.parityPiece` is a super-Weil algebra
`W.tensorProduct W'`, with factorwise parity, augmentation
`a ⊗ b ↦ W.augmentation a * W'.augmentation b` and order `W.order + W'.order`. The bound on
ordered products comes from the total augmentation filtration.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace GradedTensorProduct

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Over a commutative ring `R`, for arbitrary native `ZMod 2` gradings `𝒜` and `ℬ`, the tensor
augmentation `a ⊗ b ↦ f a * g b` of two graded maps to the trivial scalar grading is invariant
under tensor parity `a ⊗ b ↦ gradeInvolution 𝒜 a ⊗ gradeInvolution ℬ b`, in every
characteristic. -/
theorem tensorAugmentation_parity (f : 𝒜 →ₐᵍ[R] GradedAlgebra.trivialGrading R R)
    (g : ℬ →ₐᵍ[R] GradedAlgebra.trivialGrading R R) (x : 𝒜 ᵍ⊗[R] ℬ) :
    tensorAugmentation 𝒜 ℬ f g (parity 𝒜 ℬ x) = tensorAugmentation 𝒜 ℬ f g x := by
  have htriv (r : R) : GradedAlgebra.gradeInvolution (GradedAlgebra.trivialGrading R R) r = r := by
    have hr : r ∈ GradedAlgebra.trivialGrading R R 0 := by simp [GradedAlgebra.trivialGrading]
    simpa only [uzpow_zero, one_smul] using GradedAlgebra.gradeInvolution_of_mem _ hr
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change tensorAugmentation 𝒜 ℬ f g (parity 𝒜 ℬ (a ᵍ⊗ₜ[R] b)) =
        tensorAugmentation 𝒜 ℬ f g (a ᵍ⊗ₜ[R] b)
      rw [parity_tmul, tensorAugmentation_tmul, tensorAugmentation_tmul, f.map_gradeInvolution,
        g.map_gradeInvolution, htriv, htriv]
  | add x y hx hy => simp only [map_add, hx, hy]

end GradedTensorProduct

namespace SuperWeilAlgebra

variable {k : Type u} [Field k]
variable {A : Type v} [Ring A] [Algebra k A] {B : Type w} [Ring B] [Algebra k B]
variable (W : SuperWeilAlgebra k A) (W' : SuperWeilAlgebra k B)
variable [GradedAlgebra W.super.parity.parityPiece] [GradedAlgebra W'.super.parity.parityPiece]

/-- The Koszul tensor product of super-Weil algebras `W` on `A` and `W'` on `B` over a field `k`,
given supplied gradings of the parity eigenspaces of `W` and `W'`. Its carrier is the native graded
tensor product of the two eigenspace gradings, finite over `k`, with the factorwise parity and
supercommutativity laws of `GradedTensorProduct.superCommAlgebra`. Its augmentation sends `a ⊗ b`
to `W.augmentation a * W'.augmentation b` (`GradedTensorProduct.tensorAugmentation` of the
augmentations as maps to the trivial scalar grading), and its order is `W.order + W'.order`:
every ordered product of `W.order + W'.order + 1` augmentation-zero elements is zero. The
supplied gradings force `A` and `B` to be two-torsion-free. -/
def tensorProduct :
    SuperWeilAlgebra k (W.super.parity.parityPiece ᵍ⊗[k] W'.super.parity.parityPiece) where
  super := GradedTensorProduct.superCommAlgebra _ _
    (fun _ _ _ _ hx hy ↦ W.super.mul_comm_of_mem hx hy)
    (fun _ _ _ _ hx hy ↦ W'.super.mul_comm_of_mem hx hy)
  augmentation := GradedTensorProduct.tensorAugmentation _ _
    (AlgHom.toTriviallyGradedHom _ W.augmentation fun _ hx ↦
      W.augmentation.apply_eq_zero_of_mem_parityPiece_one _ W.augmentation_parity hx)
    (AlgHom.toTriviallyGradedHom _ W'.augmentation fun _ hx ↦
      W'.augmentation.apply_eq_zero_of_mem_parityPiece_one _ W'.augmentation_parity hx)
  augmentation_parity := GradedTensorProduct.tensorAugmentation_parity _ _ _ _
  moduleFinite := by
    have := W.moduleFinite
    have := W'.moduleFinite
    exact Module.Finite.equiv (GradedTensorProduct.of k _ _)
  order := W.order + W'.order
  kernel_products := AlgHom.list_ofFn_prod_eq_zero_of_pow_eq_bot _
    (GradedTensorProduct.ker_pow_eq_bot _ _ W.augmentation W'.augmentation
      (fun _ hx ↦ W.augmentation.apply_eq_zero_of_mem_parityPiece_one _ W.augmentation_parity hx)
      (fun _ hx ↦ W'.augmentation.apply_eq_zero_of_mem_parityPiece_one _ W'.augmentation_parity hx)
      _ (fun _ _ ↦ rfl)
      (W.augmentation.augmentationIdeal_pow_eq_bot W.order W.kernel_products)
      (W'.augmentation.augmentationIdeal_pow_eq_bot W'.order W'.kernel_products))

/-- The augmentation of `W.tensorProduct W'` sends `a ⊗ b` to
`W.augmentation a * W'.augmentation b`. -/
@[simp]
theorem tensorProduct_augmentation_tmul (a : A) (b : B) :
    (W.tensorProduct W').augmentation (a ᵍ⊗ₜ[k] b) = W.augmentation a * W'.augmentation b :=
  rfl

/-- The parity of `W.tensorProduct W'` sends `a ⊗ b` to `W.super.parity a ⊗ W'.super.parity b`. -/
@[simp]
theorem tensorProduct_parity_tmul (a : A) (b : B) :
    (W.tensorProduct W').super.parity (a ᵍ⊗ₜ[k] b) =
      W.super.parity a ᵍ⊗ₜ[k] W'.super.parity b :=
  GradedTensorProduct.parity_tmul_of_eigenspace _ _ a b

/-- The order of `W.tensorProduct W'` is `W.order + W'.order`. -/
@[simp]
theorem tensorProduct_order : (W.tensorProduct W').order = W.order + W'.order :=
  rfl

end SuperWeilAlgebra
