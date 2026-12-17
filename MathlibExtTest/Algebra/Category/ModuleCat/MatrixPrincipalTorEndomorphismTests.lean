/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.MatrixPrincipalTorActions
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic

/-!
# Noncommuting quotient actions and their opposite coefficient action

Over polynomial matrices with coefficients in `ℤ/6`, the two elementary
matrices give square-zero actual quotient endomorphisms and Tor actions.
Their two products are distinguished by the original nonzero coefficient
`E21`. Their sum has square one and an earned invertible action.

Right multiplication supplies the opposite coefficient action. Its two
ordered products have different original-coordinate values, and it
commutes with the left action. No nilpotence or invertibility outcome is
assumed, and no tensor or Tor factory is replaced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ModuleCat.RegularElement

namespace MathlibExtTest.MatrixPrincipalTorEndomorphisms

abbrev k := ZMod 6
abbrev R := MatrixPolynomial.polynomialRing k
abbrev N := MatrixPolynomial.coefficientModule k
abbrev a := MatrixPolynomial.firstScalar k
abbrev A := annihilatorGroup R a N

abbrev p12 : R := MatrixPolynomial.firstParameter k
def p21 : R := Matrix.single 1 0 1
def swap : R := p12 + p21

def n21 : A := ⟨MatrixPolynomial.originalCoefficient k, MatrixPolynomial.firstScalar_smul k _⟩
def n11 : A := ⟨MatrixPolynomial.imageCoefficient k, MatrixPolynomial.firstScalar_smul k _⟩
def n22 : A := ⟨Matrix.single 1 1 1, MatrixPolynomial.firstScalar_smul k _⟩

abbrev φ12 := MatrixPolynomial.matrixPrincipalQuotientEndRingHom k p12
abbrev φ21 := MatrixPolynomial.matrixPrincipalQuotientEndRingHom k p21
abbrev λ12 := MatrixPolynomial.matrixPrincipalTorEndRingHom k p12
abbrev λ21 := MatrixPolynomial.matrixPrincipalTorEndRingHom k p21
abbrev λswap := MatrixPolynomial.matrixPrincipalTorEndRingHom k swap

theorem n21_ne_zero : n21 ≠ 0 := by
  intro h
  exact MatrixPolynomial.originalCoefficient_ne_zero k (congrArg Subtype.val h)

theorem n11_ne_zero : n11 ≠ 0 := by
  intro h
  exact MatrixPolynomial.imageCoefficient_ne_zero k (congrArg Subtype.val h)

/-- The first elementary action reads the same original coefficient as the canonical map. -/
theorem λ12_n21 : λ12.asHom n21 = n11 := by
  apply Subtype.ext
  rw [MatrixPolynomial.matrixPrincipalTorEndRingHom_apply]
  exact MatrixPolynomial.firstParameter_original k

theorem λ21_n11 : λ21.asHom n11 = n21 := by
  apply Subtype.ext
  rw [MatrixPolynomial.matrixPrincipalTorEndRingHom_apply]
  change MatrixPolynomial.evaluateZero k p21 * Matrix.single 0 0 (1 : k) =
    Matrix.single 1 0 (1 : k)
  simp [p21, MatrixPolynomial.evaluateZero, Matrix.single_mul_single_same]

theorem λ21_n21 : λ21.asHom n21 = 0 := by
  apply Subtype.ext
  rw [MatrixPolynomial.matrixPrincipalTorEndRingHom_apply]
  change MatrixPolynomial.evaluateZero k p21 * Matrix.single 1 0 (1 : k) = 0
  have he : MatrixPolynomial.evaluateZero k p21 = Matrix.single 1 0 (1 : k) := by
    simp [p21, MatrixPolynomial.evaluateZero]
  rw [he]
  exact Matrix.single_mul_single_of_ne (1 : k) 1 0 1 (by decide) 1

theorem λ12_n11 : λ12.asHom n11 = 0 := by
  apply Subtype.ext
  rw [MatrixPolynomial.matrixPrincipalTorEndRingHom_apply]
  exact MatrixPolynomial.firstParameter_image_zero k

theorem p12_square_zero : p12 * p12 = 0 := by
  change Matrix.single 0 1 (1 : Polynomial k) * Matrix.single 0 1 (1 : Polynomial k) = 0
  exact Matrix.single_mul_single_of_ne (1 : Polynomial k) 0 1 0 (by decide) 1

theorem p21_square_zero : p21 * p21 = 0 := by
  change Matrix.single 1 0 (1 : Polynomial k) * Matrix.single 1 0 (1 : Polynomial k) = 0
  exact Matrix.single_mul_single_of_ne (1 : Polynomial k) 1 0 1 (by decide) 1

theorem swap_square_one : swap * swap = 1 := by
  change (p12 + p21) * (p12 + p21) = 1
  rw [add_mul, mul_add, mul_add, p12_square_zero, p21_square_zero, zero_add, add_zero]
  change Matrix.single 0 1 (1 : Polynomial k) * Matrix.single 1 0 (1 : Polynomial k) +
    Matrix.single 1 0 (1 : Polynomial k) * Matrix.single 0 1 (1 : Polynomial k) = 1
  simp only [Matrix.single_mul_single_same, one_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

theorem φ12_square_zero : φ12 * φ12 = 0 := by
  simpa only [map_mul, map_zero] using
    congrArg (MatrixPolynomial.matrixPrincipalQuotientEndRingHom k) p12_square_zero

theorem λ12_square_zero : λ12 * λ12 = 0 := by
  simpa only [map_mul, map_zero] using
    congrArg (MatrixPolynomial.matrixPrincipalTorEndRingHom k) p12_square_zero

theorem λ21_square_zero : λ21 * λ21 = 0 := by
  simpa only [map_mul, map_zero] using
    congrArg (MatrixPolynomial.matrixPrincipalTorEndRingHom k) p21_square_zero

/-- The native function-composition order returns the original nonzero input. -/
theorem product_21_12_n21 : (λ21 * λ12).asHom n21 = n21 := by
  change λ21.asHom (λ12.asHom n21) = n21
  rw [λ12_n21, λ21_n11]

/-- Reversing that same product kills the original input. -/
theorem product_12_21_n21 : (λ12 * λ21).asHom n21 = 0 := by
  change λ12.asHom (λ21.asHom n21) = 0
  rw [λ21_n21, map_zero]

theorem actions_do_not_commute : λ21 * λ12 ≠ λ12 * λ21 := by
  intro h
  have he := congrArg (fun f : End A => f.asHom n21) h
  rw [product_21_12_n21, product_12_21_n21] at he
  exact n21_ne_zero he

theorem quotient_endomorphisms_do_not_commute : φ21 * φ12 ≠ φ12 * φ21 := by
  intro h
  have he := congrArg (principalTorEndRingHom.{0, 0} R N a
    (MatrixPolynomial.firstScalar_leftRegular k)) h
  apply actions_do_not_commute
  simpa only [map_mul, MatrixPolynomial.matrixPrincipalTorEndRingHom,
    RingHom.comp_apply] using he

theorem λ12_not_mono : ¬ Mono λ12.asHom := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective λ12.asHom).1 h
  exact n11_ne_zero (hi (by simpa only [map_zero] using λ12_n11))

theorem λswap_square_one : λswap * λswap = 1 := by
  simpa only [map_mul, map_one] using
    congrArg (MatrixPolynomial.matrixPrincipalTorEndRingHom k) swap_square_one

/-- The sum of the two square-zero actions has its computed inverse equal to itself. -/
theorem λswap_isIso : IsIso λswap.asHom := by
  have hs : λswap.asHom ≫ λswap.asHom = 𝟙 A :=
    congrArg End.asHom λswap_square_one
  let e : A ≅ A :=
    { hom := λswap.asHom
      inv := λswap.asHom
      hom_inv_id := hs
      inv_hom_id := hs }
  change IsIso e.hom
  infer_instance

def c12 : MatrixPolynomial.constantRing k := Matrix.single 0 1 1
def c21 : MatrixPolynomial.constantRing k := Matrix.single 1 0 1
abbrev ρ12 := MatrixPolynomial.matrixPrincipalTorRightEndRingHom k (MulOpposite.op c12)
abbrev ρ21 := MatrixPolynomial.matrixPrincipalTorRightEndRingHom k (MulOpposite.op c21)

theorem ρ12_n21 : ρ12.asHom n21 = n22 := by
  apply Subtype.ext
  rw [MatrixPolynomial.matrixPrincipalTorRightEndRingHom_apply]
  change Matrix.single 1 0 (1 : k) * Matrix.single 0 1 (1 : k) = Matrix.single 1 1 (1 : k)
  rw [Matrix.single_mul_single_same, one_mul]

theorem opposite_product_12_21_n21 :
    (MatrixPolynomial.matrixPrincipalTorRightEndRingHom k
      (MulOpposite.op c12 * MulOpposite.op c21)).asHom n21 = 0 := by
  apply Subtype.ext
  rw [MatrixPolynomial.matrixPrincipalTorRightEndRingHom_apply]
  change Matrix.single 1 0 (1 : k) *
    (Matrix.single 1 0 (1 : k) * Matrix.single 0 1 (1 : k)) = 0
  rw [Matrix.single_mul_single_same, one_mul]
  exact Matrix.single_mul_single_of_ne (1 : k) 1 0 1 (by decide) 1

example : λ12.asHom n21 ≠ ρ12.asHom n21 := by
  rw [λ12_n21, ρ12_n21]
  intro h
  have he := congrArg (fun n : A => n.val 0 0) h
  exact (by decide : (1 : k) ≠ 0) (by simpa [n11, n22, MatrixPolynomial.imageCoefficient] using he)

example : λ21 * λ12 ≠ λ12 * λ21 := actions_do_not_commute

example : φ21 * φ12 ≠ φ12 * φ21 := quotient_endomorphisms_do_not_commute

example : λ12 * λ12 = 0 ∧ ¬ Mono λ12.asHom := ⟨λ12_square_zero, λ12_not_mono⟩

example : λ21 * λ21 = 0 ∧ λswap * λswap = 1 := ⟨λ21_square_zero, λswap_square_one⟩

example : IsIso λswap.asHom := λswap_isIso

example : λ12.asHom ≫ ρ12.asHom = ρ12.asHom ≫ λ12.asHom :=
  MatrixPolynomial.matrixPrincipalTorEndRingHom_comm_right k p12 (MulOpposite.op c12)

example : (λ21 * λ12).asHom n21 ≠
    (MatrixPolynomial.matrixPrincipalTorRightEndRingHom k
      (MulOpposite.op c12 * MulOpposite.op c21)).asHom n21 := by
  rw [product_21_12_n21, opposite_product_12_21_n21]
  exact n21_ne_zero

end MathlibExtTest.MatrixPrincipalTorEndomorphisms
