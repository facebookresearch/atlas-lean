/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.MatrixPrincipalPresentation
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorCoefficientEndomorphisms
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationAdditive

/-!
# Actual polynomial-matrix actions on principal Tor

Every polynomial matrix commutes with the central scalar matrix `X·I`.
Its actual native presentation map therefore gives an endomorphism of
the original principal quotient. These maps form a ring homomorphism.
Their principal Tor action reads as left multiplication by the evaluated
matrix on the same constant-matrix coefficient. The action kernel is
exactly the kernel of evaluation at zero, detected on the original unit
coefficient.

Right multiplication by constant matrices gives a second coefficient
action, with the opposite multiplication order. Its transported action
commutes with the polynomial-matrix action. The construction reuses the
actual linear coefficient maps and native endomorphism transport; it
does not identify the quotient with another matrix module by assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement.MatrixPolynomial

universe u

variable (k : Type u) [CommRing k]

/-- The variable scalar matrix commutes with every original polynomial matrix. -/
theorem selfPresentationRelation (p : polynomialRing k) :
    p * firstScalar k = firstScalar k * p := by
  apply Matrix.ext
  intro i j
  simp only [firstScalar, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact mul_comm _ _

/-- Actual native principal quotient maps give the full polynomial-matrix endomorphism action. -/
def matrixPrincipalQuotientEndRingHom :
    polynomialRing k →+* End (quotient.{u, 0} (polynomialRing k) (firstScalar k)) where
  toFun p := End.of (principalQuotientMap (polynomialRing k) (firstScalar k) (firstScalar k)
    p p (selfPresentationRelation k p))
  map_one' := by
    apply End.ext
    exact principalQuotientMap_id.{u, 0} (polynomialRing k) (firstScalar k)
  map_mul' p q := by
    apply End.ext
    exact (principalQuotientMap_comp.{u, 0} (polynomialRing k) (firstScalar k) (firstScalar k)
      (firstScalar k) q q p p (selfPresentationRelation k q) (selfPresentationRelation k p)).symm
  map_zero' := by
    apply End.ext
    exact principalQuotientMap_zero.{u, 0} (polynomialRing k) (firstScalar k) (firstScalar k)
  map_add' p q := by
    apply End.ext
    exact principalQuotientMap_add.{u, 0} (polynomialRing k) (firstScalar k) (firstScalar k)
      p p q q (selfPresentationRelation k p) (selfPresentationRelation k q)

theorem matrixPrincipalQuotientEndRingHom_asHom (p : polynomialRing k) :
    (matrixPrincipalQuotientEndRingHom k p).asHom =
      principalQuotientMap.{u, 0} (polynomialRing k) (firstScalar k) (firstScalar k)
        p p (selfPresentationRelation k p) := rfl

/-- Transport the actual quotient action through the native principal Tor computation. -/
def matrixPrincipalTorEndRingHom : polynomialRing k →+*
    End (annihilatorGroup (polynomialRing k) (firstScalar k) (coefficientModule k)) :=
  (principalTorEndRingHom.{u, 0} (polynomialRing k) (coefficientModule k) (firstScalar k)
    (firstScalar_leftRegular k)).comp (matrixPrincipalQuotientEndRingHom k)

/-- The transported action uses the same original coefficient and evaluated matrix. -/
theorem matrixPrincipalTorEndRingHom_apply (p : polynomialRing k)
    (n : annihilatorGroup (polynomialRing k) (firstScalar k) (coefficientModule k)) :
    ((matrixPrincipalTorEndRingHom k p).asHom n).val = evaluateZero k p * n.val := by
  change ((principalTorEndRingHom.{u, 0} (polynomialRing k) (coefficientModule k) (firstScalar k)
    (firstScalar_leftRegular k) (End.of (principalQuotientMap (polynomialRing k) (firstScalar k)
      (firstScalar k) p p (selfPresentationRelation k p)))).asHom n).val = _
  rw [principalTorEndRingHom_presentation_apply]
  rfl

/-- The original unit coefficient detects exactly the evaluation kernel of this actual action. -/
theorem matrixPrincipalTorEndRingHom_eq_zero_iff (p : polynomialRing k) :
    matrixPrincipalTorEndRingHom k p = 0 ↔ evaluateZero k p = 0 := by
  constructor
  · intro h
    let n : annihilatorGroup (polynomialRing k) (firstScalar k) (coefficientModule k) :=
      ⟨(1 : constantRing k), firstScalar_smul k _⟩
    have he := congrArg
      (fun f : End (annihilatorGroup (polynomialRing k) (firstScalar k) (coefficientModule k)) =>
        (f.asHom.hom n).val) h
    rw [matrixPrincipalTorEndRingHom_apply] at he
    change evaluateZero k p * 1 = 0 at he
    simpa only [mul_one] using he
  · intro h
    apply End.ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    rw [matrixPrincipalTorEndRingHom_apply, h, zero_mul]

/-- The original right-multiplication coefficient maps retain the opposite product order. -/
def matrixCoefficientRightEndRingHom :
    (constantRing k)ᵐᵒᵖ →+* End (coefficientModule k) where
  toFun p := End.of (rightMultiplyCoefficient k p.unop)
  map_one' := by
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * 1 = x
    exact mul_one _
  map_mul' p q := by
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * (q.unop * p.unop) = (x * q.unop) * p.unop
    exact (mul_assoc _ _ _).symm
  map_zero' := by
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * 0 = 0
    exact mul_zero _
  map_add' p q := by
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * (p.unop + q.unop) = x * p.unop + x * q.unop
    exact mul_add _ _ _

/-- The actual right coefficient action transported to the same original annihilator. -/
def matrixPrincipalTorRightEndRingHom : (constantRing k)ᵐᵒᵖ →+*
    End (annihilatorGroup (polynomialRing k) (firstScalar k) (coefficientModule k)) :=
  (principalAnnihilatorCoefficientEndRingHom (polynomialRing k) (coefficientModule k)
    (firstScalar k)).comp (matrixCoefficientRightEndRingHom k)

theorem matrixPrincipalTorRightEndRingHom_apply (p : (constantRing k)ᵐᵒᵖ)
    (n : annihilatorGroup (polynomialRing k) (firstScalar k) (coefficientModule k)) :
    ((matrixPrincipalTorRightEndRingHom k p).asHom n).val = n.val * p.unop := rfl

/-- Left and right actions commute on the original coefficient class, with their native orders. -/
@[reassoc]
theorem matrixPrincipalTorEndRingHom_comm_right (p : polynomialRing k)
    (q : (constantRing k)ᵐᵒᵖ) :
    (matrixPrincipalTorEndRingHom k p).asHom ≫ (matrixPrincipalTorRightEndRingHom k q).asHom =
      (matrixPrincipalTorRightEndRingHom k q).asHom ≫ (matrixPrincipalTorEndRingHom k p).asHom := by
  change (principalTorEndRingHom.{u, 0} (polynomialRing k) (coefficientModule k) (firstScalar k)
      (firstScalar_leftRegular k) (matrixPrincipalQuotientEndRingHom k p)).asHom ≫
        (principalAnnihilatorCoefficientEndRingHom (polynomialRing k) (coefficientModule k)
          (firstScalar k) (matrixCoefficientRightEndRingHom k q)).asHom = _
  exact principalTorEndRingHom_comm_coefficient.{u, 0} (polynomialRing k) (coefficientModule k)
    (firstScalar k) (firstScalar_leftRegular k) (matrixPrincipalQuotientEndRingHom k p)
      (matrixCoefficientRightEndRingHom k q)

end ModuleCat.RegularElement.MatrixPolynomial
