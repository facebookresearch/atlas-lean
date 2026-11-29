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

public import MathlibExt.LinearAlgebra.TensorProduct.HomFiniteFactor
public import MathlibExt.LinearAlgebra.TensorProduct.SurjectiveScalarHom

/-!
# Hom–tensor comparison through a scalar quotient

Let R,S be commutative rings with surjective algebra map R→S, and let P,N,U be S-modules
with compatible restricted R-actions. If U is finitely generated projective over S, the
R-linear coefficient comparison Hom_R(P,N)⊗_R U→Hom_R(P,N⊗_R U) is an isomorphism, with
pure value (f⊗u)(p)=f(p)⊗u. The Hom source P and target N remain arbitrary.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace TensorProduct

universe uR uS uP uN uU

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
  {P : Type uP} {N : Type uN} {U : Type uU}
  [AddCommGroup P] [AddCommGroup N] [AddCommGroup U]
  [Module R P] [Module R N] [Module R U]
  [Module S P] [Module S N] [Module S U]
  [IsScalarTower R S P] [IsScalarTower R S N] [IsScalarTower R S U]

/-- For commutative rings R,S with surjective algebra map R→S, S-modules P,N,U with compatible
restricted R-actions, and U finitely generated projective over S, identify Hom_R(P,N)⊗_R U with
Hom_R(P,N⊗_R U) by the R-linear coefficient comparison. -/
def homTensorFiniteFactorEquivOfSurjectiveScalars
    [Module.Finite S U] [Module.Projective S U]
    (h : Function.Surjective (algebraMap R S)) :
    (P →ₗ[R] N) ⊗[R] U ≃ₗ[R] P →ₗ[R] N ⊗[R] U :=
  rTensorHomScalarInputEquiv h ≪≫ₗ
    (homTensorFiniteFactorEquiv S P N U).restrictScalars R ≪≫ₗ
      rTensorHomScalarOutputEquiv h

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
P,N,U, with U finitely generated projective over S, the scalar-quotient Hom equivalence
satisfies (f⊗_R u)(p)↦f(p)⊗_R u for R-linear f:P→N. -/
theorem homTensorFiniteFactorEquivOfSurjectiveScalars_tmul
    [Module.Finite S U] [Module.Projective S U]
    (h : Function.Surjective (algebraMap R S)) (f : P →ₗ[R] N) (u : U) (p : P) :
    homTensorFiniteFactorEquivOfSurjectiveScalars (P := P) (N := N) (U := U) h
        (f ⊗ₜ[R] u) p = f p ⊗ₜ[R] u := by
  simp [homTensorFiniteFactorEquivOfSurjectiveScalars, homTensorFiniteFactorEquiv,
    rTensorHomScalarInputEquiv, rTensorHomScalarOutputEquiv,
    TensorProduct.congr_tmul, TensorProduct.rTensorHomToHomRTensor_apply,
    TensorProduct.equivOfCompatibleSMul, LinearEquiv.arrowCongr,
    LinearMap.extendScalarsOfSurjectiveEquiv]

/-- For commutative rings R,S with surjective algebra map R→S and compatible S- and R-actions on
P,N,U, with U finitely generated projective over S, the forward linear map of the
scalar-quotient Hom equivalence is the coefficient comparison f⊗u↦(p↦f(p)⊗u). -/
theorem homTensorFiniteFactorEquivOfSurjectiveScalars_toLinearMap
    [Module.Finite S U] [Module.Projective S U]
    (h : Function.Surjective (algebraMap R S)) :
    (homTensorFiniteFactorEquivOfSurjectiveScalars (P := P) (N := N) (U := U) h).toLinearMap =
      rTensorHomToHomRTensor (.id R) P N U := by
  apply TensorProduct.ext'
  intro f u
  apply LinearMap.ext
  intro p
  change homTensorFiniteFactorEquivOfSurjectiveScalars (P := P) (N := N) (U := U) h
      (f ⊗ₜ[R] u) p = rTensorHomToHomRTensor (.id R) P N U (f ⊗ₜ[R] u) p
  rw [homTensorFiniteFactorEquivOfSurjectiveScalars_tmul,
    TensorProduct.rTensorHomToHomRTensor_apply]

end TensorProduct
