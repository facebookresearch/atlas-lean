/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Algebra.Algebra.Tower

/-!
# Tensor–Hom scalar change through a quotient

Let R,S be commutative rings with surjective algebra map R→S, and let M,J,U be S-modules
with compatible restricted R-actions. Scalar-change equivalences identify the R- and
S-linear Hom spaces and their tensor products. If M is finitely generated projective over
S, the R-linear Hom–tensor comparison is an isomorphism with pure value
f⊗u↦(m↦f(m)⊗u). The tensor factor U and target J remain arbitrary.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace TensorProduct

universe uR uS uM uJ uU

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type uM} {J : Type uJ} {U : Type uU}
  [AddCommGroup M] [AddCommGroup J] [AddCommGroup U]
  [Module R M] [Module R J] [Module R U]
  [Module S M] [Module S J] [Module S U]
  [IsScalarTower R S M] [IsScalarTower R S J] [IsScalarTower R S U]

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
M,J,U, identify Hom_R(M,J)⊗_R U with Hom_S(M,J)⊗_S U as R-modules, extending f to S-linearity
and preserving the pure tensor f⊗u. -/
def rTensorHomScalarInputEquiv
    (h : Function.Surjective (algebraMap R S)) :
    (M →ₗ[R] J) ⊗[R] U ≃ₗ[R] (M →ₗ[S] J) ⊗[S] U := by
  letI : CompatibleSMul R S (M →ₗ[S] J) U :=
    CompatibleSMul.of_algebraMap_surjective _ _ h
  let eHom : (M →ₗ[R] J) ≃ₗ[R] M →ₗ[S] J :=
    LinearMap.extendScalarsOfSurjectiveEquiv h
  exact TensorProduct.congr eHom (LinearEquiv.refl R U) ≪≫ₗ
    TensorProduct.equivOfCompatibleSMul S R R (M →ₗ[S] J) U

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
M,J,U, identify Hom_S(M,J⊗_S U) with Hom_R(M,J⊗_R U) as R-modules, using the tensor
scalar-change map that preserves pure tensors. -/
def rTensorHomScalarOutputEquiv
    (h : Function.Surjective (algebraMap R S)) :
    (M →ₗ[S] J ⊗[S] U) ≃ₗ[R] M →ₗ[R] J ⊗[R] U := by
  letI : CompatibleSMul R S J U :=
    CompatibleSMul.of_algebraMap_surjective _ _ h
  let eTensor : J ⊗[S] U ≃ₗ[R] J ⊗[R] U :=
    TensorProduct.equivOfCompatibleSMul R S R J U
  exact (LinearMap.extendScalarsOfSurjectiveEquiv
    (R := R) (S := S) (M := M) (N := J ⊗[S] U) h).symm ≪≫ₗ
      (LinearEquiv.refl R M).arrowCongr eTensor

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
M,J,U, if M is finitely generated projective over S, the R-linear Hom–tensor comparison gives
Hom_R(M,J)⊗_R U≃Hom_R(M,J⊗_R U), f⊗u↦(m↦f(m)⊗u). -/
def rTensorHomEquivOfSurjectiveScalars
    [Module.Projective S M] [Module.Finite S M]
    (h : Function.Surjective (algebraMap R S)) :
    (M →ₗ[R] J) ⊗[R] U ≃ₗ[R] M →ₗ[R] J ⊗[R] U :=
  rTensorHomScalarInputEquiv h ≪≫ₗ
    (_root_.rTensorHomEquivHomRTensor S M J U).restrictScalars R ≪≫ₗ
      rTensorHomScalarOutputEquiv h

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
M,J,U, with M finitely generated projective over S, the scalar-change Hom–tensor equivalence
sends f⊗_R u to m↦f(m)⊗_R u. -/
theorem rTensorHomEquivOfSurjectiveScalars_tmul
    [Module.Projective S M] [Module.Finite S M]
    (h : Function.Surjective (algebraMap R S)) (f : M →ₗ[R] J) (u : U) (m : M) :
    rTensorHomEquivOfSurjectiveScalars (M := M) (J := J) (U := U) h (f ⊗ₜ[R] u) m =
      f m ⊗ₜ[R] u := by
  simp [rTensorHomEquivOfSurjectiveScalars, rTensorHomScalarInputEquiv,
    rTensorHomScalarOutputEquiv, TensorProduct.congr_tmul,
    _root_.rTensorHomEquivHomRTensor_apply, TensorProduct.rTensorHomToHomRTensor_apply,
    TensorProduct.equivOfCompatibleSMul, LinearEquiv.arrowCongr,
    LinearMap.extendScalarsOfSurjectiveEquiv]

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
M,J,U, with M finitely generated projective over S, the forward linear map of the scalar-change
Hom–tensor equivalence is f⊗u↦(m↦f(m)⊗u). -/
theorem rTensorHomEquivOfSurjectiveScalars_toLinearMap
    [Module.Projective S M] [Module.Finite S M]
    (h : Function.Surjective (algebraMap R S)) :
    (rTensorHomEquivOfSurjectiveScalars (M := M) (J := J) (U := U) h).toLinearMap =
      TensorProduct.rTensorHomToHomRTensor (.id R) M J U := by
  apply TensorProduct.ext'
  intro f u
  apply LinearMap.ext
  intro m
  change rTensorHomEquivOfSurjectiveScalars (M := M) (J := J) (U := U) h
      (f ⊗ₜ[R] u) m = TensorProduct.rTensorHomToHomRTensor (.id R) M J U (f ⊗ₜ[R] u) m
  rw [rTensorHomEquivOfSurjectiveScalars_tmul, TensorProduct.rTensorHomToHomRTensor_apply]

end TensorProduct
