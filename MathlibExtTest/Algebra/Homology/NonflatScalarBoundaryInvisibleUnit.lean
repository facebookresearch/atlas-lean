/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NoncommMatrixBoundaryInvisibleUnit
public import MathlibExtTest.Algebra.Homology.NonflatScalarRestrictedInvisibleMiddle

/-!
# The original nonflat integer restriction retains the invisible nontrivial action unit

The published actual restriction maps the original native matrix
unit to an integral two-action unit. Its boundary observation is
identity, its middle difference is detected, and original tensor monicity still fails.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatScalarBoundaryUnit

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryObservation
open MathlibExt.ProductActionScalar MathlibExtTest.RegularMatrixTwoAction
open MathlibExtTest.NonflatScalarInvisible

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "D" => firstLoopActionDefectFamily (R := ℤ) g (fun m => mul_comm _ _)
local notation "V" => (H.obj X).V

/-- **The original restricted coefficient is its actual native endomorphism element.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

Let \(a_H=\mathrm{End.of}(H(f))\), where \(H\) is the published actual
integer scalar restriction and \(f=2E_{12}\) is the original two-action coefficient.

Source: derived here.
-/
def alpha : End (H.obj X) := End.of (H.map coefficient)

/-- **The actual natural integral family retains the original restricted selected defect.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

The existing native scalar-restriction defect equation gives
\(D(HX)=H(d_X)\), with the original module carrier and both monoid actions retained.

Source: derived here.
-/
theorem restricted_family_original : D.app (H.obj X) =
    H.map (firstLoopActionDefect (R := S) g (fun m => mul_comm _ _) X) := by
  exact (scalarActionRestriction_defect φ g (fun m => mul_comm _ _) X).symm

/-- **The original restricted invisible coefficient lies in the actual native ideal.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

The original \(H(f)\) has zero native boundary coefficients, so
\(a_H\in I_D\), retaining its original two-action endomorphism and natural defect.

Source: derived here.
-/
theorem alpha_invisible : alpha ∈ boundaryInvisibleIdeal D (H.obj X) := by
  apply (boundaryInvisibleIdeal_original_iff D (H.obj X) alpha).mpr
  simpa only [restricted_family_original] using restrictedInvisibleCoefficient.property

/-- **The actual original restricted invisible endomorphism is nonzero.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

The published actual \(H(f)\ne0\) gives \(a_H\ne0\), retaining the
original integral coefficient values and native action endomorphism ring.

Source: derived here.
-/
theorem alpha_nonzero : alpha ≠ 0 := by
  intro h
  have hs := congrArg End.asHom h
  change H.map coefficient = End.addEquiv (X := H.obj X) 0 at hs
  exact restricted_coefficient_nonzero (by simpa only [map_zero] using hs)

/-- **The original restricted perturbation is the actual native mapped unit.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

Let \(u_H=1+a_H\), on the original integral two-action object \(H(X)\).
It is the actual native End image of the original matrix unit \(u=1+a\).

Source: derived here.
-/
def originalUnit : End (H.obj X) := 1 + alpha

/-- **The actual restriction preserves the original invisible-unit value.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

The native functor-endomorphism map sends the original matrix unit
to \(u_H\), by the existing additive and identity laws of the actual scalar restriction.

Source: derived here.
-/
theorem originalUnit_mapped : originalUnit =
    (H.mapEnd (X := X)) MathlibExtTest.NoncommMatrixBoundaryUnit.originalUnit := by
  apply (End.homEquiv).injective
  change 𝟙 (H.obj X) + H.map coefficient = H.map (𝟙 X + coefficient)
  rw [H.map_add, H.map_id]

/-- **The actual original restricted perturbation is a native unit.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

The original matrix unit maps through the actual native monoid homomorphism
\(H.\mathrm{mapEnd}\), giving \(\mathrm{IsUnit}(u_H)\) without an isomorphism premise.

Source: derived here.
-/
theorem originalUnit_isUnit : IsUnit originalUnit := by
  rw [originalUnit_mapped]
  exact MathlibExtTest.NoncommMatrixBoundaryUnit.originalUnit_isUnit.map (H.mapEnd (X := X))

/-- **The actual original restricted unit is a nontrivial action isomorphism.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

One has \(\mathrm{IsIso}(u_H.\mathrm{asHom})\) and \(u_H\ne1\),
using the earned native unit and original nonzero invisible coefficient.

Source: derived here.
-/
theorem originalUnit_nontrivial_isIso : IsIso originalUnit.asHom ∧ originalUnit ≠ 1 := by
  refine ⟨(CategoryTheory.isUnit_iff_isIso originalUnit).mp originalUnit_isUnit, ?_⟩
  intro h
  apply alpha_nonzero
  apply add_left_cancel (a := (1 : End (H.obj X)))
  simpa only [originalUnit, add_zero] using h

/-- **The actual integral boundary observation sees the nontrivial original unit as identity.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

The original \(a_H\in I_D\) gives \(\Omega_D(u_H)=1\), with original
native kernel/cokernel endomorphism rings and integral two-action structures retained.

Source: derived here.
-/
theorem originalUnit_boundary_identity :
    boundaryEndRepresentation D (H.obj X) originalUnit = 1 := by
  have ha : boundaryEndRepresentation D (H.obj X) alpha = 0 := RingHom.mem_ker.mp alpha_invisible
  rw [originalUnit, map_add, map_one, ha, add_zero]

/-- **The actual original restricted unit has a detected invisible middle difference.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

For original \(a_H=u_H-1\ne0\), one has \(\Phi_I(a_H)\ne0\),
despite the identity observation at both original boundary endomorphism rings.

Source: derived here.
-/
theorem originalUnit_middle_difference_nonzero :
    invisibleIdealMiddleProbe D (H.obj X) ⟨alpha, alpha_invisible⟩ ≠ 0 := by
  intro h
  have hz := (invisibleIdealMiddleProbe_zero_iff D (H.obj X) ⟨alpha, alpha_invisible⟩).mp h
  exact alpha_nonzero (congrArg Subtype.val hz)

/-- **The genuine original nonflat tensor obstruction remains beside the invisible unit.**
Use the published actual integer restriction \(H\) of the original
\(M_2(\mathbb Z/4)\) two-action module \(X\) and coefficient \(f=2E_{12}\).
All integral carriers, action loops and original nonflat tensor controls are retained.

Multiplication by four on \(\mathbb Z\) is injective, while tensoring that map
with the original integral module \(V=(H(X)).V\) is not injective.
The original \(u_H\) is a nontrivial
action unit with identity boundary observation and a detected middle difference.

Source: derived here.
-/
theorem actual_nonflat_boundary_unit_control :
    Function.Injective ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) ∧
      IsUnit originalUnit ∧ originalUnit ≠ 1 :=
  ⟨integer_four_injective, integer_four_tensor_not_injective, originalUnit_isUnit,
    originalUnit_nontrivial_isIso.2⟩

end MathlibExtTest.NonflatScalarBoundaryUnit
