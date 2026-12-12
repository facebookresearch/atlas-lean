/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction of tensor products

For commutative algebras `A` and `B` over a commutative ring `R`, the tensor of the
quotient maps induces an algebra equivalence
`(A ⊗[R] B)_red ≃ₐ[R] (A_red ⊗[R] B_red)_red`. Its inverse descends the tensor
inclusions into `(A ⊗[R] B)_red`, then uses the tensor universal property and descends
through the nilradical once more. Both sides are reduced after forming the tensor product.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] (A B : CommAlgCat.{v} R)

local notation "Red[" X "]" => (Functor.obj (reductionFunctor R) X : CommAlgCat R)
local notation "Tensor[" X "," Y "]" => CommAlgCat.of R (X ⊗[R] Y)
local notation "T" => Tensor[A,B]
local notation "TensorRed" => Tensor[Red[A],Red[B]]
local notation "q[" X "]" => NatTrans.app (reductionUnit R) X

/-- The tensor of the two nilradical quotient homomorphisms. -/
def tensorReductionMap : T ⟶ TensorRed :=
  ofHom (Algebra.TensorProduct.map q[A].hom q[B].hom)

/-- The reduced tensor of quotient maps sends the class of `a ⊗ₜ b` to the class of
`[a] ⊗ₜ [b]`. -/
@[simp]
theorem reductionMap_tensorReductionMap_tmul (a : A) (b : B) :
    reductionMap (tensorReductionMap A B) (q[T] (a ⊗ₜ[R] b)) =
      q[TensorRed] (q[A] a ⊗ₜ[R] q[B] b) := rfl

/-- The map from the tensor of the reductions into the reduction of the original tensor.
Its restrictions to the two factors descend the two tensor inclusions composed with
`A ⊗[R] B ⟶ (A ⊗[R] B)_red`. -/
def tensorReducedToReduction : TensorRed ⟶ Red[T] := by
  letI : IsScalarTower R R Red[T] := ⟨fun r s t ↦ mul_smul r s t⟩
  exact ofHom (Algebra.TensorProduct.lift (R := R) (S := R) (C := Red[T])
    (reductionLift (ofHom Algebra.TensorProduct.includeLeft ≫ q[T])).hom
    (reductionLift (ofHom Algebra.TensorProduct.includeRight ≫ q[T])).hom
    (fun _ _ ↦ Commute.all _ _))

/-- The tensor map formed from the descended inclusions sends `[a] ⊗ₜ [b]` to `[a ⊗ₜ b]`. -/
@[simp]
theorem tensorReducedToReduction_tmul (a : A) (b : B) :
    tensorReducedToReduction A B (q[A] a ⊗ₜ[R] q[B] b) = q[T] (a ⊗ₜ[R] b) := by
  change q[T] (a ⊗ₜ[R] (1 : B)) * q[T] ((1 : A) ⊗ₜ[R] b) = _
  have h : (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) = a ⊗ₜ[R] b := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (map_mul q[T].hom _ _).symm.trans (congrArg q[T].hom h)

/-- The comparison is an isomorphism, with forward map the reduction of the tensor of the
quotients, and inverse the descent of `tensorReducedToReduction`. -/
def reductionTensorIso : Red[T] ≅ Red[TensorRed] where
  hom := reductionMap (tensorReductionMap A B)
  inv := reductionLift (tensorReducedToReduction A B)
  hom_inv_id := by
    apply (cancel_epi q[T]).mp
    apply hom_ext
    apply Algebra.TensorProduct.ext'
    intro a b
    change reductionLift (tensorReducedToReduction A B)
      (reductionMap (tensorReductionMap A B) (q[T] (a ⊗ₜ[R] b))) = q[T] (a ⊗ₜ[R] b)
    rw [reductionMap_tensorReductionMap_tmul]
    exact tensorReducedToReduction_tmul A B a b
  inv_hom_id := by
    apply (cancel_epi q[TensorRed]).mp
    apply hom_ext
    apply Algebra.TensorProduct.ext'
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change reductionMap (tensorReductionMap A B)
      (tensorReducedToReduction A B (q[A] a ⊗ₜ[R] q[B] b)) = q[TensorRed] (q[A] a ⊗ₜ[R] q[B] b)
    rw [tensorReducedToReduction_tmul, reductionMap_tensorReductionMap_tmul]

/-- Reduction of `A ⊗[R] B` is algebra-equivalent to reduction of `A_red ⊗[R] B_red`. -/
def reductionTensorEquiv : Red[T] ≃ₐ[R] Red[TensorRed] := algEquivOfIso (reductionTensorIso A B)

/-- The forward algebra homomorphism is induced by the tensor of the quotient maps. -/
theorem reductionTensorEquiv_toAlgHom :
    (reductionTensorEquiv A B).toAlgHom = (reductionMap (tensorReductionMap A B)).hom := rfl

/-- The inverse algebra homomorphism is induced by the two descended tensor inclusions. -/
theorem reductionTensorEquiv_symm_toAlgHom :
    (reductionTensorEquiv A B).symm.toAlgHom =
      (reductionLift (tensorReducedToReduction A B)).hom := rfl

/-- The equivalence reads the two quotient coordinates on a pure tensor representative. -/
@[simp]
theorem reductionTensorEquiv_tmul (a : A) (b : B) :
    reductionTensorEquiv A B (q[T] (a ⊗ₜ[R] b)) = q[TensorRed] (q[A] a ⊗ₜ[R] q[B] b) :=
  reductionMap_tensorReductionMap_tmul A B a b

/-- The inverse equivalence sends the class of `[a] ⊗ₜ [b]` to the class of `a ⊗ₜ b`. -/
@[simp]
theorem reductionTensorEquiv_symm_tmul (a : A) (b : B) :
    (reductionTensorEquiv A B).symm (q[TensorRed] (q[A] a ⊗ₜ[R] q[B] b)) = q[T] (a ⊗ₜ[R] b) :=
  tensorReducedToReduction_tmul A B a b

end CommAlgCat
