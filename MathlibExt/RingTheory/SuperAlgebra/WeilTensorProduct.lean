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

Let `W` and `W'` be super-Weil algebras on `A` and `B` over a field `k`, whose parity eigenspaces
carry supplied gradings, and let the identity-parity eigenspaces of `k` carry a supplied grading.
Their native Koszul tensor product `W.super.parity.parityPiece ᵍ⊗[k] W'.super.parity.parityPiece`
is a super-Weil algebra `W.tensorProduct W'`, with factorwise parity, augmentation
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
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]
variable [GradedAlgebra (AlgHom.id R R).parityPiece]

/-- Over a commutative ring `R`, with caller-supplied factor and scalar identity-parity
eigenspace gradings, the tensor augmentation `a ⊗ b ↦ f a * g b` of two grading-preserving
scalar maps is invariant under tensor parity `a ⊗ b ↦ p a ⊗ q b`. -/
theorem tensorAugmentation_parity
    (f : p.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece)
    (g : q.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece) (x : p.parityPiece ᵍ⊗[R] q.parityPiece) :
    tensorAugmentation p q f g (parity p q x) = tensorAugmentation p q f g x := by
  obtain ⟨x, rfl⟩ := (of R p.parityPiece q.parityPiece).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change tensorAugmentation p q f g (parity p q (a ᵍ⊗ₜ[R] b)) =
        tensorAugmentation p q f g (a ᵍ⊗ₜ[R] b)
      rw [parity_tmul, tensorAugmentation_tmul, tensorAugmentation_tmul, f.map_parity,
        g.map_parity]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end GradedTensorProduct

namespace SuperWeilAlgebra

variable {k : Type u} [Field k]
variable {A : Type v} [Ring A] [Algebra k A] {B : Type w} [Ring B] [Algebra k B]
variable (W : SuperWeilAlgebra k A) (W' : SuperWeilAlgebra k B)
variable [GradedAlgebra W.super.parity.parityPiece] [GradedAlgebra W'.super.parity.parityPiece]
variable [GradedAlgebra (AlgHom.id k k).parityPiece]

/-- The Koszul tensor product of super-Weil algebras `W` on `A` and `W'` on `B` over a field `k`,
given supplied gradings of the parity eigenspaces of `W`, of `W'` and of the identity parity of
`k`. Its carrier is the native graded tensor product of the two parity gradings, finite over `k`,
with the factorwise parity and supercommutativity laws of `GradedTensorProduct.superAlgebra`. Its
augmentation sends `a ⊗ b` to `W.augmentation a * W'.augmentation b`
(`GradedTensorProduct.tensorAugmentation`), and its order is `W.order + W'.order`: every ordered
product of `W.order + W'.order + 1` augmentation-zero elements is zero. -/
def tensorProduct :
    SuperWeilAlgebra k (W.super.parity.parityPiece ᵍ⊗[k] W'.super.parity.parityPiece) where
  super := GradedTensorProduct.superAlgebra W.super W'.super
  augmentation := GradedTensorProduct.tensorAugmentation W.super.parity W'.super.parity
    (AlgHom.toParityGradedHom _ _ W.augmentation W.augmentation_parity)
    (AlgHom.toParityGradedHom _ _ W'.augmentation W'.augmentation_parity)
  augmentation_parity := GradedTensorProduct.tensorAugmentation_parity _ _ _ _
  moduleFinite := by
    have := W.moduleFinite
    have := W'.moduleFinite
    exact Module.Finite.equiv (GradedTensorProduct.of k _ _)
  order := W.order + W'.order
  kernel_products := AlgHom.list_ofFn_prod_eq_zero_of_pow_eq_bot _
    (GradedTensorProduct.ker_pow_eq_bot W.super.parity W'.super.parity W.augmentation
      W'.augmentation W.augmentation_parity W'.augmentation_parity _ (fun _ _ ↦ rfl)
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
  GradedTensorProduct.parity_tmul _ _ a b

/-- The order of `W.tensorProduct W'` is `W.order + W'.order`. -/
@[simp]
theorem tensorProduct_order : (W.tensorProduct W').order = W.order + W'.order :=
  rfl

end SuperWeilAlgebra
