/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatMatrixNonzeroScalarQuotientTransport
public import MathlibExtTest.Algebra.Homology.NonflatScalarBoundaryInvisibleUnit

/-!
# The original nontrivial invisible unit retains its nonzero actual quotient class under restriction

The original unit1+2E12 is not identity but has the identity boundary
observation. Its actual quotient class equals the nonzero unit class,
and faithful integer restriction retains that class on a nonflat module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatUnitScalarQuotient

open CategoryTheory MathlibExt.ScalarBoundaryObservation MathlibExt.BoundaryObservation
open MathlibExt.ProductActionScalar MathlibExtTest.RegularMatrixTwoAction
open MathlibExtTest.NonflatMatrixScalarQuotient

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "D" => firstLoopActionDefectFamily (R := S) g (fun m => mul_comm _ _)
local notation "u" => MathlibExtTest.NoncommMatrixBoundaryUnit.originalUnit
local notation "V" => (H.obj X).V

/-- **The original nontrivial unit has the actual unit boundary-quotient class.**
Use the published original \(M_2(\mathbb Z/4)\) two-action module \(X\),
its nontrivial unit \(u=1+2E_{12}\), selected first-loop family \(D\),
and actual integer restriction \(H\). All original quotient and nonflat controls are retained.

The published original \(u=1+2E_{12}\) has \(\Omega_D(u)=1\), so its
actual quotient class is \([u]=[1]\), while \(u\ne1\) as an action endomorphism.

Source: derived here.
-/
theorem originalUnit_class_one : Ideal.Quotient.mk (boundaryInvisibleIdeal D X) u =
    Ideal.Quotient.mk (boundaryInvisibleIdeal D X) 1 := by
  apply (boundary_observation_eq_iff_quotient_eq D X u 1).mp
  rw [MathlibExtTest.NoncommMatrixBoundaryUnit.originalUnit_boundary_identity, map_one]

/-- **The original invisible unit has a nonzero actual quotient class.**
Use the published original \(M_2(\mathbb Z/4)\) two-action module \(X\),
its nontrivial unit \(u=1+2E_{12}\), selected first-loop family \(D\),
and actual integer restriction \(H\). All original quotient and nonflat controls are retained.

The original native class \([u]=[1]\) is nonzero, by the actual
scalar-two kernel detection that makes the invisible ideal proper.

Source: derived here.
-/
theorem originalUnit_class_nonzero : Ideal.Quotient.mk (boundaryInvisibleIdeal D X) u ≠ 0 := by
  rw [originalUnit_class_one]
  exact original_one_class_nonzero

/-- **The actual quotient class retains the original native unit property.**
Use the published original \(M_2(\mathbb Z/4)\) two-action module \(X\),
its nontrivial unit \(u=1+2E_{12}\), selected first-loop family \(D\),
and actual integer restriction \(H\). All original quotient and nonflat controls are retained.

The published actual \(u\) is a unit in the original action endomorphism ring.
Its native ideal quotient class is a unit by the actual quotient ring homomorphism.

Source: derived here.
-/
theorem originalUnit_class_isUnit : IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) u) :=
  MathlibExtTest.NoncommMatrixBoundaryUnit.originalUnit_isUnit.map
    (Ideal.Quotient.mk (boundaryInvisibleIdeal D X)).toMonoidHom

/-- **Actual integer restriction retains the nonzero original unit quotient class.**
Use the published original \(M_2(\mathbb Z/4)\) two-action module \(X\),
its nontrivial unit \(u=1+2E_{12}\), selected first-loop family \(D\),
and actual integer restriction \(H\). All original quotient and nonflat controls are retained.

The native injective transport preserves \([u]\ne0\) on the original
nonflat integral two-action module, without asserting exactness of tensoring.

Source: derived here.
-/
theorem restricted_originalUnit_class_nonzero :
    scalarBoundaryQuotientRingMap φ g (fun m => mul_comm _ _) X
      (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) u) ≠ 0 := by
  intro h
  exact originalUnit_class_nonzero
    ((scalarBoundaryQuotientRingMap_zero_iff φ g (fun m => mul_comm _ _) X _).mp h)

/-- **The actual scalar transport preserves the original quotient unit.**
Use the published original \(M_2(\mathbb Z/4)\) two-action module \(X\),
its nontrivial unit \(u=1+2E_{12}\), selected first-loop family \(D\),
and actual integer restriction \(H\). All original quotient and nonflat controls are retained.

The native ring map \(\overline H\) sends the original unit class
to a unit class on the original integral restricted action object.

Source: derived here.
-/
theorem restricted_originalUnit_class_isUnit :
    IsUnit (scalarBoundaryQuotientRingMap φ g (fun m => mul_comm _ _) X
      (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) u)) :=
  originalUnit_class_isUnit.map
    (scalarBoundaryQuotientRingMap φ g (fun m => mul_comm _ _) X).toMonoidHom

/-- **The original nonflat tensor obstruction remains beside faithful unit quotient transport.**
Use the published original \(M_2(\mathbb Z/4)\) two-action module \(X\),
its nontrivial unit \(u=1+2E_{12}\), selected first-loop family \(D\),
and actual integer restriction \(H\). All original quotient and nonflat controls are retained.

Integer scalar-four multiplication is injective, while tensoring that
original map with \(V\) is not. The same original integral action retains the actual
nonzero quotient unit transported by faithful scalar restriction.

Source: derived here.
-/
theorem original_nonflat_unit_quotient_control :
    Function.Injective ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) ∧
      scalarBoundaryQuotientRingMap φ g (fun m => mul_comm _ _) X
        (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) u) ≠ 0 :=
  ⟨integer_four_injective, integer_four_tensor_not_injective, restricted_originalUnit_class_nonzero⟩

end MathlibExtTest.NonflatUnitScalarQuotient
